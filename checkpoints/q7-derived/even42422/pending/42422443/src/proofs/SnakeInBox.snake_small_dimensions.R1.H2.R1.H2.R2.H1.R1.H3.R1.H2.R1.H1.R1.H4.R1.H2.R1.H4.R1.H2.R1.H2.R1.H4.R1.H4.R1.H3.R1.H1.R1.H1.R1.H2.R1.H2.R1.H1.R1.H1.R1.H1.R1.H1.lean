import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 8191345268403510935620) (lf 57349)) (node (lf 125906229469349) (lf 123156845395979) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421857) (lf 1080973872201269276) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 90169483231246) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 3195229) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 1026930675532202056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695883) (lf 138554573062268) (lf 1695883) (lf 1695883)) (node (lf 68726792429613) (lf 103365099356196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805780631) (lf 11275427880) (lf 10805780631) (lf 10805780631)) (node (lf 64325255864357) (lf 92369446043676) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 7231916385199915925512) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 8117450182627737239578) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 810733704162213916) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 105565599039546) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567320846287667228) (lf 8781370831999322030092) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 140204511576254) (lf 8781541981979301953572) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 131954482987054) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 1080973872335487006) (lf 1859779) (lf 1859779)) (node (lf 1612349146650951718) (lf 130851414065166) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1206988891270258698) (lf 3424615) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941189316623) (lf 1117009268907638868) (lf 26941189316623) (lf 26941189316623)) (node (lf 909391) (lf 78074452492296) (lf 909391) (lf 909391)) (node (lf 9298226494919463764140) (lf 108863462883376) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8043618172539944263818) (lf 14228217940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515671) (lf 94568603549726) (lf 1515671) (lf 1515671)) (node (lf 15101255881) (lf 8707754990291166740488) (lf 15101255881) (lf 15101255881)) (node (lf 2039993) (lf 108862389141536) (lf 2039993) (lf 2039993))) (node (node (lf 8191210140077751713934) (lf 878294296917508126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472891) (lf 16107765832) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 129751768203276) (lf 69825364418591) (lf 69825364418591)) (node (lf 3416479) (lf 120958896275516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 10920688686960707141640) (lf 1144021519816441908) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7896134315035445444742) (lf 1008916279237083180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 8117459183229922230286) (lf 16711999689) (lf 16711999689))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 855780697969049742) (lf 16107962563) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 22549217352) (lf 107761266884616) (lf 22549217352) (lf 22549217352)) (node (lf 140203773452463) (lf 122059079008326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521223397517) (lf 16913031292) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 16107503656) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 8707502790911056789516) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 8191246169420499304480) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 1035914785042776094) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 16913268860) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918370892693662) (lf 8781532961585907662860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162383) (lf 129757271130206) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 11879653513) (lf 954870336271843392) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 1080969476167958586) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664419893416) (lf 120956614574106) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 136355549569144) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 1666398940121808978) (lf 8191093043734633545754) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1302559) (lf 954870333587488792) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 102266258800686) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 6493947545257412608012) (lf 16846135515) (lf 16846135515)) (node (lf 1139548161054703804) (lf 8117360116132747804708) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528088969251) (lf 1035920282600914984) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 6420223628153316507676) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 103363622961166) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391773) (lf 8707854091473201627184) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3522857) (lf 8781650085962545086532) (lf 548869)) (node (lf 6641602578041397330052) (lf 1116999921515298860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 1008923974744850460) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369543845) (lf 7305649321597894688782) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3162463) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 131954818703432) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794187) (lf 1144052859924365436) (lf 1794187) (lf 1794187)) (node (lf 1639378441399468076) (lf 122056797306916) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 12416458905) (lf 13087637548) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 102265050841116) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540282755446259734) (lf 8707655911099364409352) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16712114389) (lf 8191246166121964421146) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365609119) (lf 878307490923020316) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 16107651130) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218701) (lf 7231862344203410636812) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523849793) (lf 8707863092075386617892) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1144021519413788718) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 9150368779262130241576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 8191147080333092323342) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3178861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61027123585039) (lf 123159665205334) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 7231763262812585050120) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 130853695766576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143888236557) (lf 1835019) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954029718) (lf 16107421726) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430052505) (lf 8781641045777941495816) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 130852622024736) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749209) (lf 878297595452440606) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 15034122324) (lf 139100906021037) (lf 139100906021037)) (node (lf 12913288357382309134366) (lf 8117360102938608271372) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 963872584167505978) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 16175112393) (lf 8191345238716696985614) (lf 16175112393) (lf 16175112393))) (node (node (lf 1234031379621265427) (lf 3506547) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 8781505959783715618958) (lf 1035953271707844708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 129751499767816) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 129757136912476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506572230797) (lf 878287699444989976) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526441) (lf 102266124582956) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 90169349013516) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389500989) (lf 8707863089876363362336) (lf 8389500989) (lf 8389500989))) (node (node (lf 1008894837821505688) (lf 1144001176099864606) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 138553766936676) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 8781541968785162420236) (lf 15101321377) (lf 15101321377)) (node (lf 3293455) (lf 7305757426680649449520) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 1026926277485690944) (lf 33538393350181) (lf 33538393350181)) (node (lf 876623) (lf 1080973874617188416) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 90170691190816) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 139654084452478) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287651155091538) (lf 8117306057544056471560) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056419) (lf 108861986488346) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 1026927927625547800) (lf 34636831121423) (lf 34636831121423)) (node (lf 137451705696443) (lf 125356003328046) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070875) (lf 8191048000041778364428) (lf 14967070875) (lf 14967070875)) (node (lf 1139544861982818492) (lf 7231970443788607258660) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 55528894308389) (lf 1116999921246863400) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 7822194192156302082076) (lf 17114325151) (lf 17114325151)) (node (lf 64328208785445) (lf 122055320911886) (lf 64328208785445) (lf 64328208785445)) (node (lf 3440927) (lf 8781713125362212110384) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548883) (lf 3506479) (lf 8781641079862801956934) (lf 548883)) (node (lf 8412526040113556504708) (lf 837765197531136046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305052832) (lf 1144037461124431900) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 134705543946405) (lf 8781388847497343172622) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 122891) (lf 3514795) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 1144024265844047944) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 6051162634893771505672) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 1540156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 17044376608787) (lf 13087703092) (lf 17044376608787) (lf 17044376608787)) (node (lf 1098981675520925860) (lf 117658213859356) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967038151) (lf 8117414143935113560072) (lf 14967038151) (lf 14967038151)) (node (lf 16980549813) (lf 8781650062872800903194) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 963877533110681628) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 15033958464) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265136760400524181660) (lf 8707601870102859120652) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1729451534465302592) (lf 107763951239216) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 123158390014004) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9150539916047970631720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 7305757407988951777294) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 8707502788712033533960) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538449985582) (lf 122058407919676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51129237069837) (lf 15302418532) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 95668786282536) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 5682236762817187397644) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 8781442900588476366880) (lf 16980599003) (lf 16980599003))) (node (node (lf 1297071879269629976) (lf 864777999202385950) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139101174472885) (lf 138552693194836) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 7231970430594467725324) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 131953878720570) (lf 11342766217) (lf 11342766217)) (node (lf 4899512329) (lf 1144046258291195948) (lf 4899512329) (lf 4899512329)) (node (lf 16712081609) (lf 8781650056275731136526) (lf 16712081609) (lf 16712081609))) (node (node (lf 115459056910483) (lf 3408249) (lf 115459056910483) (lf 115459056910483)) (node (lf 35737416622125) (lf 1144039659006836836) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 84671522357256) (lf 6107619411) (lf 6107619411)) (node (lf 16175194349) (lf 130857722298476) (lf 16175194349) (lf 16175194349))) (node (node (lf 121508719763613) (lf 878296495538143256) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622825) (lf 117659287601196) (lf 16711622825) (lf 16711622825)) (node (lf 6241869907) (lf 107761535320076) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 107763145932836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453062808) (lf 837761898996252712) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228243487) (lf 17047617662) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 8707863078881247084556) (lf 7181475939) (lf 7181475939)) (node (lf 3522835) (lf 8191237171017337569328) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 131954483134528) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 1144046259633373248) (lf 1695949) (lf 1695949)) (node (lf 15906726115) (lf 107762877497376) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3309953) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 1144052856904466556) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330785989) (lf 96766150443016) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 130852219371546) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882882575) (lf 1116999920173121560) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 87970325725196) (lf 1810525) (lf 1810525)) (node (lf 8523604031) (lf 7305793448880598712356) (lf 8523604031) (lf 8523604031))) (node (node (lf 88255274414894044026257412) (lf 1144021519011135528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 1080959578549895196) (lf 35738221944865) (lf 35738221944865)) (node (lf 13134604253569890156580) (lf 6936669404126758780942) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277089) (lf 8191246184813662093372) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 8707863122861712195676) (lf 1204357)) (node (lf 3154452519) (lf 1026927929101942830) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 9297915704756752678942) (lf 581699) (lf 581699)) (node (lf 61029808136231) (lf 108861181181966) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3457381) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 1026937272601968724) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480269) (lf 7305541231908302716936) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 1818718) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957989897477251082) (lf 13087801408) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 466983) (lf 16107405340) (lf 466983) (lf 466983)) (node (lf 999917328870719638) (lf 8707745983091911983112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 8191093047033168429088) (lf 2039929) (lf 2039929))) (node (node (lf 8191075032088930599054) (lf 131951865454620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899516968988) (lf 139650862661696) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976408625308) (lf 107761535320076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3162371) (lf 129754184122416) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 131953476067380) (lf 26940786647049) (lf 26940786647049)) (node (lf 56630687899719) (lf 1144037461929738280) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023721) (lf 8117450176030667472910) (lf 15504023721) (lf 15504023721))) (node (node (lf 783713206178758790) (lf 3260783) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458762415) (lf 125359359549540) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 90169080578056) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 122058944790596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51131384602653) (lf 1966275) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120705081) (lf 109962437656616) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 7231763265011608305676) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 8191237162221244547104) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 963857191004717086) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 15302656100) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 7305793435686459179020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244301) (lf 130855172161606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3260747) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 1144021520219095098) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646791) (lf 1080969475765305396) (lf 1646791) (lf 1646791)) (node (lf 1117024664420122824) (lf 96767358402586) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 5838675991) (lf 3506553) (lf 5838675991) (lf 5838675991)) (node (lf 1369121227842879528) (lf 1135033559263707238) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990128) (lf 90170288537626) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 990895282853224602) (lf 864774700667502616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1414164371881811994) (lf 136350985551916) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8255168603) (lf 129751768203276) (lf 8255168603) (lf 8255168603)) (node (lf 139104664527037) (lf 129753378816036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15235063971) (lf 954870334661230632) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 131956428963864) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 87970459942926) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490073) (lf 8191246178216592326704) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679499) (lf 131956429455444) (lf 1679499) (lf 1679499)) (node (lf 1126030764565946594) (lf 129753110380576) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1261038684137005078) (lf 13087506460) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1080961229026328744) (lf 15033630744) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134705007206597) (lf 120955406614536) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566565) (lf 7231970438291049119770) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615255) (lf 711654512359882780) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 109963242962996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846287716436) (lf 7305631306099873546252) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 140204578824383) (lf 8781532974780047196196) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125906229436579) (lf 864785695783780396) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543137) (lf 7379535384781250838556) (lf 4362543137) (lf 4362543137)) (node (lf 15369789605) (lf 87970459942926) (lf 15369789605) (lf 15369789605)) (node (lf 3195173) (lf 8117459212916736180292) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 8707854102468317904964) (lf 90117)) (node (lf 99517413499013) (lf 1026915282369413164) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691323553) (lf 9298059818845317169180) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676901) (lf 6493992582353198022670) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 3277149) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577765) (lf 1026930679290298440) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 139654084690046) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517284) (lf 107763145932836) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268893321) (lf 11274838056) (lf 10268893321) (lf 10268893321)) (node (lf 11363716799950966136868) (lf 94568469331996) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1540282755446358086) (lf 7305703361494888349704) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 7852433461) (lf 8191237158922709663770) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326807) (lf 878300893853155356) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 109963645616186) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 90169349013516) (lf 139103322218715) (lf 139103322218715)) (node (lf 140203706269886) (lf 8191345250811324891172) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 1116999921649516590) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 131956429013022) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 7231916388498450808846) (lf 16040911075) (lf 16040911075))) (node (node (lf 9887652997285959254020) (lf 3457383) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34637904994319) (lf 1135023667417153620) (lf 34637904994319) (lf 34637904994319)) (node (lf 647183) (lf 6051171642093026263048) (lf 647183) (lf 647183)) (node (lf 9298240007367613317292) (lf 120958090969136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 8043618171440365453450) (lf 14228676692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564839) (lf 95668115193886) (lf 1564839) (lf 1564839)) (node (lf 16711950551) (lf 8781541966586139164680) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 120957017227296) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 774706006654812190) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 136352864600136) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913288357382577635406) (lf 130851279847436) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3449251) (lf 122058407919676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 878307492936286266) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486430125394151096454) (lf 1080973873275011116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999657) (lf 8191246159524894654478) (lf 16711999657) (lf 16711999657))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 136354475827320) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549217352) (lf 108860778528776) (lf 22549217352) (lf 22549217352)) (node (lf 140203773255855) (lf 129755660517446) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 103914654638235) (lf 17046790270) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 136350717116456) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 8781289767206029213708) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615709) (lf 8707755003485306273824) (lf 8389615709) (lf 8389615709))) (node (node (lf 123708011454621) (lf 131951999672350) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 17047486590) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371950412022486253726) (lf 8117459182130410602508) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211535) (lf 130856782774366) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 963875882702389312) (lf 12416524425) (lf 12416524425)) (node (lf 13490495625) (lf 131956429242426) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664285675688) (lf 122056126218266) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10671562903) (lf 3375485) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 138554572365948) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995625029) (lf 6936714436824497684488) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 8707601877799440515098) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 963853892469833752) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 105564793733166) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 7231817308207136849932) (lf 14832853147) (lf 14832853147)) (node (lf 1139548161054572732) (lf 8191147092427720228900) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 55528357404707) (lf 1035935127954047016) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325179) (lf 1008898685977034780) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 107761669537806) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490077) (lf 8781641067768174051376) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3440941) (lf 8781713136357328388164) (lf 155655)) (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 1080981568782778396) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079493) (lf 8117306060842591354894) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 900812294652502150) (lf 3277151) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915460010125) (lf 1117002668079775816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925259) (lf 5239505895649074839560) (lf 1925259) (lf 1925259)) (node (lf 139104396091627) (lf 129753378816036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12416393353) (lf 11678081070) (lf 12416393353) (lf 12416393353)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038163) (lf 8781442887394336833544) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 8707755000186771390490) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 900805696709787676) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 136351925076026) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 7305649320498383061004) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523817025) (lf 8781650068370359042084) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1597579) (lf 3473719) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 878307492533633076) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 1080966176425066536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 8707655914397899292686) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707914) (lf 3195245) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11142112670088899641358) (lf 1026938375871692886) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449862223) (lf 7305550239107557474312) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 107764756545596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537319477275) (lf 1835147) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 136350046027806) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 8781650052977196253192) (lf 16711868569) (lf 16711868569)) (node (lf 114248139091603012690067514) (lf 7231916398394055458848) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 35736342732825) (lf 810734803673841694) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021021) (lf 125358553464916) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862875) (lf 8191147079233580695564) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 120959433146436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 123158390063162) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528773) (lf 131956429127724) (lf 4899528773) (lf 4899528773)) (node (lf 16175112361) (lf 8707854072781503954958) (lf 16175112361) (lf 16175112361))) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 131956697751652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 130851011411976) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 130856648556636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 121508719730843) (lf 711652313336627224) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526425) (lf 105564659515436) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 1146892) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389369917) (lf 8781650066171335786528) (lf 8389369917) (lf 8389369917))) (node (node (lf 8265006124671624773784) (lf 1144021518340046878) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 138553901154406) (lf 4362592287) (lf 4362592287)) (node (lf 15101304993) (lf 8191345237617185357836) (lf 15101304993) (lf 15101304993)) (node (lf 3326223) (lf 8707709976285125509168) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 1026927930309902400) (lf 26941055082509) (lf 26941055082509)) (node (lf 647179) (lf 131956429291584) (lf 647179) (lf 647179)) (node (lf 7449960547) (lf 1310752) (lf 7449960547) (lf 7449960547))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 1135043458626453624) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304900) (lf 8191093033839028895752) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056403) (lf 120956614574106) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1035911486507892760) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261210) (lf 126455514972206) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14698569883) (lf 8707556834106585333772) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 7305757420083579682852) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 1134999474403246120) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588751483038) (lf 1008900885000323100) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418382426180) (lf 129751902421006) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490079) (lf 7305793462074738245692) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 8707863110767084290118) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 878307492130979886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194036617376) (lf 9298185919634883772444) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003074083391570215076) (lf 96766553096206) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3375461) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 1144024269602144328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13758931085) (lf 76974940848136) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 1605700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673631771) (lf 12483387450) (lf 32437673631771) (lf 32437673631771)) (node (lf 134153036562613) (lf 15033663516) (lf 134153036562613) (lf 134153036562613)) (node (lf 14967038103) (lf 8781496930589865377800) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 90170691190816) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 123158389817372) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 16107700288) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811344028) (lf 8781388846397831544844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 211114689265728) (lf 108863462883376) (lf 211114689265728) (lf 211114689265728)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1026919680415924276) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9150548923247225389096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175128805) (lf 8117414147233648443406) (lf 16175128805) (lf 16175128805))) (node (node (lf 9961593097067773902854) (lf 3342701) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524477583) (lf 1135024763170685014) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 8781289765007005958152) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538181550126) (lf 130854501072956) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 51131384569883) (lf 15436177510) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 98967321215016) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 6051171644292049518604) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 7231970441589584003104) (lf 16980598971) (lf 16980598971))) (node (node (lf 1297071879269613592) (lf 878307491057238046) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 106115557073053) (lf 15034138710) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 7305757406889440149516) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 120959567364166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 131954483085370) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512069) (lf 1008911881324724270) (lf 13490512069) (lf 13490512069)) (node (lf 16712081577) (lf 87971265249306) (lf 16712081577) (lf 16712081577))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 1144039662764933220) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151123) (lf 6493947543058389352456) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107185) (lf 87971265249306) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730829) (lf 783709907374686232) (lf 121508719730829) (lf 121508719730829)) (node (lf 9150449853405299277976) (lf 15033794604) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255152219) (lf 108861046964236) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180221) (lf 108862657576996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1335331) (lf 864783496760524840) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 138555109113976) (lf 8523341871) (lf 8523341871)) (node (lf 7181492323) (lf 8781650055176219508748) (lf 7181492323) (lf 7181492323)) (node (lf 3375385) (lf 8707746005082144538672) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 1116999922857476160) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 1080981571735568456) (lf 1679555) (lf 1679555)) (node (lf 16846266603) (lf 108862389141536) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 10201686040) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 92369177608216) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 103363220307976) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 7231916395095520575514) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030431759) (lf 1134990678310223896) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026805) (lf 139649654702126) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 6493974566855176880140) (lf 68725718605909) (lf 68725718605909)) (node (lf 69827243532351) (lf 8117450188125295378468) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 88255274414894044227608580) (lf 810742500255236140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575921) (lf 9150368772665060474908) (lf 4362575921) (lf 4362575921)) (node (lf 13134604257418382180388) (lf 7231817309306648477710) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293473) (lf 8707755018878469062716) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 8781650099156684619868) (lf 1335429)) (node (lf 6912548903) (lf 1035923581135798318) (lf 6912548903) (lf 6912548903)) (node (lf 1614019) (lf 9371702681051725103134) (lf 1614019) (lf 1614019)) (node (lf 1612349146651181126) (lf 120955809267726) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 1026937276360065108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 8117197971152999383048) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 1933420) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421711769747) (lf 13422362635) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103722518) (lf 136349911810076) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101255893) (lf 8781532959386884407304) (lf 15101255893) (lf 15101255893)) (node (lf 206716307144760) (lf 8781388857392947822624) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 8191210140627843104918) (lf 1134992877333479452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 117661166649416) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 130853695766576) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 131954483036212) (lf 31338833158153) (lf 31338833158153)) (node (lf 98530627489893313900199942) (lf 1135039058768003112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 8191237152325639897102) (lf 16712081639) (lf 16712081639))) (node (node (lf 927828394254614662) (lf 3285391) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131403519221903) (lf 126458871177318) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 1114120) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485287) (lf 129755526299716) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51131384569869) (lf 16644137080) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 116559507521576) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 7305550241306580729868) (lf 15101141145) (lf 15101141145)) (node (lf 16846250171) (lf 8707745996286051516448) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863954585) (lf 123158389833758) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 15436873830) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 8117450174931155845132) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 122060555403356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 12416524453) (lf 900825487919087680) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 1080973873811882036) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122792) (lf 103364428267546) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 2080563219) (lf 3539321) (lf 2080563219) (lf 2080563219)) (node (lf 1369129474381430828) (lf 1135033563021803622) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698602707) (lf 8191047997842755108872) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 6936714446720102334490) (lf 958563) (lf 958563))) (node (node (lf 8117414157133615939724) (lf 878307490654584856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414197357364871227) (lf 138550008840236) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6376087579) (lf 130851279847436) (lf 6376087579) (lf 6376087579)) (node (lf 139104664395965) (lf 130852890460196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 124255955353763) (lf 123158389915688) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575583) (lf 1144046256949018648) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8707755012281399296048) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083657170950) (lf 3473751) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 954873085252239432) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 1135039061720793172) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 130852622024736) (lf 1941613) (lf 1941613))) (node (node (lf 1261038683667218440) (lf 10604339230) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1080969475564880044) (lf 16107372568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364932) (lf 122054918258696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 7305757414586021543962) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615247) (lf 878288799225069596) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 15033860148) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567303803656110108) (lf 8117288045344570212364) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 140203773386943) (lf 8117459195324550135844) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413531813) (lf 878307491996762156) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362477601) (lf 7822257242551085383708) (lf 4362477601) (lf 4362477601)) (node (lf 130307497681093) (lf 7231844330904412749838) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227941) (lf 8191246189211708604484) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 8781641078763290329156) (lf 155653)) (node (lf 125906229502117) (lf 1026927928967725100) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 1080980469271134236) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 6936714440123032567822) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 3293533) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511117) (lf 1035937878545055816) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925315) (lf 1144046262049292388) (lf 1925315) (lf 1925315)) (node (lf 1639370194860933164) (lf 108862657576996) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 101715631349897) (lf 13087604776) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387172460931514421) (lf 95667980976156) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1540282755446358038) (lf 8117360100739585015816) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16980582645) (lf 8781532969282489057306) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 837755301926486044) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 15033909306) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 6493992581253686394892) (lf 139103322218709) (lf 139103322218709)) (node (lf 1148555359906676926) (lf 8707854084876131860516) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 1135002772938129454) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 1144046257351671838) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 7305703364793423233038) (lf 15504007367) (lf 15504007367))) (node (node (lf 774704907278172292) (lf 3506535) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060943) (lf 1144030862913814612) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 78074452492296) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 122057602613296) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539877081226) (lf 14362435670) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564823) (lf 109961766567966) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 8191345235418162102280) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 122056528871456) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022470681) (lf 878296495940796446) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 138551887888456) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913148743045081579550) (lf 7231916387398939181068) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3482023) (lf 129754989428796) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218145800) (lf 900827140340645946) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466154191170060422) (lf 7896161321232462676012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503794345) (lf 8707754993589701623822) (lf 15503794345) (lf 15503794345))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082833550) (lf 138553499082876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 2752590) (lf 120955406614536) (lf 2752590) (lf 2752590)) (node (lf 9372026984762366017742) (lf 130855172161606) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506840682651) (lf 17047249022) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 138549740404776) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 84671790792716) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566557) (lf 8781541979780278698016) (lf 8389566557) (lf 8389566557))) (node (node (lf 123708011454617) (lf 131954482855966) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 16107995236) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 8191246158425383026700) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 130857722298476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 963877535526600768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646729) (lf 1144046259230720058) (lf 1646729) (lf 1646729)) (node (lf 1925227) (lf 129752707727386) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849709) (lf 138554572824700) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327672045637) (lf 7231862342004387381256) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007267) (lf 96767358402586) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 123158389784600) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001528610971) (lf 109962840309806) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070931) (lf 7305604284502109274124) (lf 14967070931) (lf 14967070931)) (node (lf 1139548160517701820) (lf 8707655926492527198244) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 29140078370853) (lf 131952670761000) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 1080956280014962716) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918501) (lf 108861181181966) (lf 64328745918501) (lf 64328745918501)) (node (lf 3359007) (lf 8707863098672456384560) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3408175) (lf 8191345269503022563398) (lf 286727)) (node (lf 8412490009117514285188) (lf 1144008872681259052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305118384) (lf 131956428996636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134706081079461) (lf 8191093037137563779086) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502148) (lf 3318163) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304812884133) (lf 1117002671837872200) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634058124478226382986) (lf 76974940848136) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091621) (lf 130852890460196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 828750302635278472) (lf 13087653934) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859460773) (lf 109961632350236) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134471) (lf 7231970428395444469768) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 8191345245313766752282) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076311) (lf 954848892238331932) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221912093) (lf 138550948364346) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053652125) (lf 8117306059743079727116) (lf 139103053652125) (lf 139103053652125)) (node (lf 8389599297) (lf 8781713118765142343716) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 900827139937992756) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 9150422822457658785832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 8781442890692871716878) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567662002214) (lf 131955757768790) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989263) (lf 8117206978352254140424) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538450182222) (lf 108864268189756) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51129505521691) (lf 1835203) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 138549069316126) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 8781713103371979554824) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 8117360113933724549152) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625612834976808796184) (lf 878300893987373086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 16107864148) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 8707655913298387664908) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 122058944790596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 1026922978950807610) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 1144037462198173740) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711983305) (lf 8781641049076476379150) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 5903651732698609958920) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 129757271130206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 103914654638221) (lf 756688309610414104) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 109962706092076) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 96766418878476) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 96768029491236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008911880453079196) (lf 783718703467708456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341807) (lf 16644964472) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 8707854071681992327180) (lf 123709958095008) (lf 123709958095008)) (node (lf 3358995) (lf 7305793455477668479024) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 1035933476740448320) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 1135030264285593664) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 96767761055776) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429708439) (lf 3211649) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 1144050657881211000) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804051) (lf 8707601867903835865096) (lf 14832804051) (lf 14832804051)) (node (lf 137455329886418) (lf 122056126218266) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 52231030448159) (lf 131951597019160) (lf 52231030448159) (lf 52231030448159)) (node (lf 137451571470490) (lf 16107552814) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846119067) (lf 8781343810401557757964) (lf 16846119067) (lf 16846119067)) (node (lf 8523833407) (lf 8707709969688055742500) (lf 8523833407) (lf 8523833407))) (node (node (lf 88255274414894044227608610) (lf 1135014319756378152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 8412490002516081475612) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 130851414065166) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178785) (lf 8781532987974186729532) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 8781650087062056714310) (lf 1106053)) (node (lf 1368103) (lf 954870335063883822) (lf 1368103) (lf 1368103)) (node (lf 869298094524989600) (lf 1135039057962696732) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1892455) (lf 103363622961166) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025444) (lf 963886881576763476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906611405) (lf 6493884492663606050824) (lf 15906611405) (lf 15906611405)) (node (lf 130307497500845) (lf 1622086) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50029859659795) (lf 13087752250) (lf 50029859659795) (lf 50029859659795)) (node (lf 134152768102564) (lf 125354795368476) (lf 134152768102564) (lf 134152768102564)) (node (lf 14430036119) (lf 7305793433487435923464) (lf 14430036119) (lf 14430036119)) (node (lf 16443547829) (lf 6493992592248802672672) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 1026906486276390940) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810909) (lf 136352327729216) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811278492) (lf 96766418878476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 211114689232960) (lf 120958090969136) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1026927929504596020) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 1117015864165466152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999717) (lf 8781496933888400261134) (lf 16711999717) (lf 16711999717))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221927) (lf 1144031962425442390) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 84671522357256) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735783) (lf 108864805060676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537319477261) (lf 15436636262) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 102265856147496) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 78074720927756) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 7305757417884556427296) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 954849991749959710) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 125358687682646) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 8117414146134136815628) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178765) (lf 122059079008326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 1135009370007896122) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512069) (lf 1080969475362652206) (lf 13490512069) (lf 13490512069)) (node (lf 16174882985) (lf 90170288537626) (lf 16174882985) (lf 16174882985))) (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (node (lf 35737416605737) (lf 131956831969382) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 6936669400828223897608) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 6493974574551758274586) (lf 16175194289) (lf 16175194289))) (node (node (lf 846764701413228684) (lf 878297595049787416) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638710399003) (lf 125355869110316) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869851) (lf 120955675049996) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 120957285662756) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1306097770557636643) (lf 878307491728326696) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 8523341855) (lf 139654620758136) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 8781713105571002810380) (lf 15504023779) (lf 15504023779)) (node (lf 3408153) (lf 8781532981377116962864) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 1135014321366990912) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794253) (lf 1144037464077221960) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 120957017227296) (lf 16040943843) (lf 16040943843))) (node (node (lf 18143619768329) (lf 13087473688) (lf 18143619768329) (lf 18143619768329)) (node (lf 864788446912544936) (lf 95667712540696) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443482325) (lf 107761266884616) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 7305703371390492999706) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550798358) (lf 1143997877564981272) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 102266661453876) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294557) (lf 6936696424625011425292) (lf 51133398294557) (lf 51133398294557)) (node (lf 14093884496544365527102) (lf 8191237164420267802660) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517145063587) (lf 878300894926897196) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362575905) (lf 9297942725255005323292) (lf 4362575905) (lf 4362575905)) (node (lf 15906676963) (lf 8191048001141289992206) (lf 15906676963) (lf 15906676963)) (node (lf 3326241) (lf 8781541995173441486908) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 8781713149551467921500) (lf 1597573)) (node (lf 6912598055) (lf 1035935128356700206) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 7822194193255813709854) (lf 1630403) (lf 1630403)) (node (lf 1612349146651181094) (lf 122055320911886) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 1206980094170578948) (lf 3359079) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8707709976289488437388) (lf 1035944475614822484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647239) (lf 8190984947447971807240) (lf 647239) (lf 647239)) (node (lf 8855504637150434525356) (lf 1949806) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6862900449933387776138) (lf 13422911560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 138548935098396) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 8117459179931387346952) (lf 16711868629) (lf 16711868629)) (node (lf 2040053) (lf 96767761055776) (lf 2040053) (lf 2040053))) (node (node (lf 8191210140627843104910) (lf 1144000076588236828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187757) (lf 15034024008) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232909938719) (lf 120955675049996) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227907) (lf 107764756545596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 1116999922052169780) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 9298275998224501112872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128777) (lf 8707745986390446866446) (lf 16175128777) (lf 16175128777))) (node (node (lf 927837190347636870) (lf 3309935) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403384938639) (lf 16107962379) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998018190) (lf 96766150443016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203773485231) (lf 130855037943876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020239958042) (lf 16644595832) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8120639529) (lf 15033761832) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 8117206980551277395980) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 8781532972581023940640) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454623) (lf 1026907585788018718) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 1966304) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 8191237151226128269324) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293453) (lf 129757136912476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 11342749833) (lf 900827140743299136) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 131956429193268) (lf 13490512009) (lf 13490512009)) (node (lf 1080990369708572840) (lf 107762474844186) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 5838659603) (lf 3187075) (lf 5838659603) (lf 5838659603)) (node (lf 1369129474381430824) (lf 1144040758518464614) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134419) (lf 6051252706886319079432) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 7305649328194964455450) (lf 958547) (lf 958547))) (node (node (lf 990895282651873420) (lf 900827138058944536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11585104751533025091610) (lf 139649520484396) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967087323) (lf 6051225687487578062860) (lf 14967087323) (lf 14967087323)) (node (lf 139104127525053) (lf 7231916400593078714404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 1026913083346157608) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1008893188418813980) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520133) (lf 1163278) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162395) (lf 8781541988576371720240) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205152083657170948) (lf 3490135) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11068316686594672459788) (lf 963880284506996808) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1794255) (lf 131956429471830) (lf 1794255) (lf 1794255)) (node (lf 59930565189677) (lf 1343524) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10330428900450345598984) (lf 13087522846) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1080969475564880040) (lf 138548666662936) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 129751499767816) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 8117414153830718210074) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282395) (lf 756690508633669660) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 16107601972) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567320846287716380) (lf 8191075021639542636556) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 140204511707358) (lf 8191246171619522560036) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 125905692598437) (lf 900827139401121836) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 8412553052910864777244) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681061) (lf 7305631307199385174030) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309861) (lf 8707755023276515573828) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3506473) (lf 8707863109667572662340) (lf 286725)) (node (lf 125906229436549) (lf 1116987274916986924) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171361) (lf 9298113862040845713436) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 7231862345302922264590) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3342685) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812916909) (lf 131954817695755) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 1144050660901109880) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517228) (lf 120957285662756) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805780617) (lf 11543863340) (lf 10805780617) (lf 10805780617)) (node (lf 1387172460663054372) (lf 98966515908636) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1540278906820018198) (lf 8191147077034557440008) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712114405) (lf 8117459189826991996954) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326799) (lf 864776899690758172) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 125356808634426) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928797) (lf 6936714439023520940044) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849849) (lf 8781641061171104284708) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1135014320159031342) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 7822194198753371848744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007335) (lf 8117360104038119899150) (lf 15504007335) (lf 15504007335))) (node (node (lf 918820095354028164) (lf 3539303) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026049777679) (lf 1144030866671910996) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 6493893499862860808200) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 129754184122416) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 15033679902) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 8707854069482969071624) (lf 16711868617) (lf 16711868617)) (node (lf 8389615707) (lf 129753110380576) (lf 8389615707) (lf 8389615707))) (node (node (lf 35736342749213) (lf 783713205909569566) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 139651399532616) (lf 103916399599773) (lf 103916399599773)) (node (lf 12913288357382577569822) (lf 7305703363693911605260) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3514795) (lf 130854501072956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 10920724719606218129416) (lf 954865384912748602) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486466157489704943750) (lf 9150539918246993887276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081637) (lf 8781541969884674048014) (lf 16712081637) (lf 16712081637))) (node (node (lf 5570256915) (lf 3473779) (lf 5570256915) (lf 5570256915)) (node (lf 1071961176731410574) (lf 139653010710654) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 2752584) (lf 122054918258696) (lf 2752584) (lf 2752584)) (node (lf 9372026984762366017710) (lf 122060555403356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914386186381) (lf 702645114081869848) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 98967589650476) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 87970325725196) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389501021) (lf 8781641058972081029152) (lf 8389501021) (lf 8389501021))) (node (node (lf 864779649745649816) (lf 1134993976845107230) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 136354743648356) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8707754992490189996044) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 7231970450385677025328) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 123158390112320) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 1008916280579260480) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 130852219371546) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 139654083887115) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879364) (lf 7305649318299359805448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 107762474844186) (lf 2007251) (lf 2007251))) (node (node (lf 18144022421519) (lf 1026904287253135384) (lf 18144022421519) (lf 18144022421519)) (node (lf 104466222637210) (lf 15033810990) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846151899) (lf 8117261023746805940236) (lf 16846151899) (lf 16846151899)) (node (lf 9335178535360133824700) (lf 8781442902787499622436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528357437477) (lf 131954482937896) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 7379472334386467536924) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 120955809267726) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408159) (lf 8781650074967428808752) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 8707854103567829532742) (lf 548871)) (node (lf 8412526037914533249156) (lf 878300895061114926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118368) (lf 1117015863360159772) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497435301) (lf 8707601871202370748430) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 3342687) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1135017070347386952) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738501) (lf 5682227753418909384712) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 1441840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 12080734260) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 116558702215196) (lf 103366442524836) (lf 103366442524836)) (node (lf 14430134423) (lf 7305757404690416893960) (lf 14430134423) (lf 14430134423)) (node (lf 16980549845) (lf 8781641055673546145818) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 963856091493089308) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311917) (lf 109964048269376) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 8191093036038052151308) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 211114689265784) (lf 103365904662576) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 954870335466537012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 1080980470076440616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 7231970431693979353102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 131955758227542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 8190993954647226564616) (lf 7449731087) (lf 7449731087)) (node (lf 13503516619794991923246) (lf 120958896275516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 33537051025421) (lf 15301959780) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 94569274638376) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 78074720927756) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 8191147090228696973344) (lf 16980599019) (lf 16980599019))) (node (node (lf 1297071879269629980) (lf 837756401438113822) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115557138589) (lf 136353669906516) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862863) (lf 8781442889593360089100) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 882795696314450053) (lf 3162439) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879653543) (lf 1035930178205564986) (lf 11879653543) (lf 11879653543)) (node (lf 4899528713) (lf 1135039059036438572) (lf 4899528713) (lf 4899528713)) (node (lf 16711983273) (lf 8707863079980758712334) (lf 16711983273) (lf 16711983273))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 1135032463510175844) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933395) (lf 6051225685288554807304) (lf 5704933395) (lf 5704933395)) (node (lf 9372022478413690945710) (lf 130856782774366) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506840682637) (lf 774702708119928856) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 116559775957036) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 103363488743436) (lf 6376104027) (lf 6376104027)) (node (lf 114852565098911132447113276) (lf 103365099356196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1008911880453079192) (lf 878297596123529256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 16913399932) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 8781641047976964751372) (lf 6913040483) (lf 6913040483)) (node (lf 3391763) (lf 8117450194722365145136) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 1035935129564659776) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 1135039060378615872) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040960235) (lf 103364830920736) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3277185) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 1144052853146370172) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916741) (lf 8781388844198808289288) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 129752707727386) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 131954482806808) (lf 52228882915343) (lf 52228882915343)) (node (lf 137451705688218) (lf 136351119769646) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029675162) (lf 6051252709085342334988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523735135) (lf 8781496945983028166692) (lf 8523735135) (lf 8523735135))) (node (node (lf 88255274378863047984037892) (lf 1144006673658003496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592289) (lf 6862972507520915324956) (lf 4362592289) (lf 4362592289)) (node (lf 13134568224772871192612) (lf 6051225688587089690638) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211553) (lf 8117459208518689669180) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 8781713137456840015942) (lf 1138821)) (node (lf 2751782947) (lf 123158389964846) (lf 2751782947) (lf 2751782947)) (node (lf 565315) (lf 1144046257217454108) (lf 565315) (lf 565315)) (node (lf 61029808365639) (lf 107761669537806) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1171595) (lf 3424613) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 123159530987604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832738445) (lf 7231754255613330292744) (lf 14832738445) (lf 14832738445)) (node (lf 139104127393965) (lf 1802332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85232590831888008332066826) (lf 12886040640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134153036538020) (lf 126454307012636) (lf 134153036538020) (lf 134153036538020)) (node (lf 122609976631447) (lf 8117450172732132589576) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443416757) (lf 8117306070738196004896) (lf 16443416757) (lf 16443416757))) (node (node (lf 7010483411371519295630) (lf 1035913685531148316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570745373) (lf 138551351017536) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298154428528259072156) (lf 103363488743436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 211114555015232) (lf 122057602613296) (lf 211114555015232) (lf 211114555015232)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 1035935128759353396) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 1135030262674980904) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 7305793436785970806798) (lf 15504023753) (lf 15504023753))) (node (node (lf 9961593105864873598986) (lf 3211631) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 105015240155279) (lf 1144031966183538774) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 87970057289736) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 120959433146436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521677) (lf 1966219) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 105564391079976) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 6493893502061884063756) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 8781496943784004911136) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 954870333990141982) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472861) (lf 16107880534) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 8707709956493916209164) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 129755660517446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 11879653541) (lf 1135014320964337722) (lf 11879653541) (lf 11879653541)) (node (lf 110514274869385) (lf 1008911881727377460) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711753897) (lf 1261594) (lf 16711753897) (lf 16711753897))) (node (node (lf 2080579607) (lf 3473785) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 1117019164512288870) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698586323) (lf 7231817306008113594376) (lf 14698586323) (lf 14698586323)) (node (lf 16175177905) (lf 7231844337501482516506) (lf 16175177905) (lf 16175177905))) (node (node (lf 990879889489084556) (lf 837753102903230488) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 67624059232283) (lf 16107536428) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376087635) (lf 122055186694156) (lf 6376087635) (lf 6376087635)) (node (lf 139104664527069) (lf 122056797306916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11208532131) (lf 900827139132686376) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 139654889193596) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 84671925010446) (lf 15504007331) (lf 15504007331)) (node (lf 3424537) (lf 8117459201921619902512) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 1144019867797536832) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925325) (lf 1144046260170244168) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 122056528871456) (lf 16846282987) (lf 16846282987))) (node (node (lf 31338296188937) (lf 10470121500) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855301943827497320616) (lf 109961363914776) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 108860778528776) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 8117360110635189665818) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572614550765582) (lf 1144021517937393688) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026781) (lf 105565196386356) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 7231844329804901122060) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204578824415) (lf 8707745998485074772004) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413499043) (lf 878304193461829676) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362543153) (lf 9371729701549977747484) (lf 4362543153) (lf 4362543153)) (node (lf 15369789637) (lf 6051252710184853962766) (lf 15369789637) (lf 15369789637)) (node (lf 3359011) (lf 8781641074365243818044) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 8781713150650979549278) (lf 1138823)) (node (lf 11342766243) (lf 131953073414190) (lf 11342766243) (lf 11342766243)) (node (lf 1728707) (lf 1080969474288910366) (lf 1728707) (lf 1728707)) (node (lf 1612345298024710182) (lf 129751902421006) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1206988890263601156) (lf 3408231) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1433647) (lf 131955624009812) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 8781280757807751200776) (lf 778319) (lf 778319)) (node (lf 9298240007368015970476) (lf 107763951239216) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8043492070650799079562) (lf 13423370312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515687) (lf 92369580261406) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 8191246156226359771144) (lf 14430150809) (lf 14430150809)) (node (lf 16712114361) (lf 107762877497376) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140627843072142) (lf 756691608145297438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187741) (lf 125357748158536) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364451359) (lf 122055186694156) (lf 69825364451359) (lf 69825364451359)) (node (lf 3252619) (lf 108864268189756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145828) (lf 1144013270727770164) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489772093634) (lf 7822257251347178405932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128745) (lf 8781532962685419290638) (lf 16175128745) (lf 16175128745))) (node (node (lf 927837191354310794) (lf 3342703) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131404458745999) (lf 16107962507) (lf 131404458745999) (lf 131404458745999)) (node (lf 22549217352) (lf 103363220307976) (lf 22549217352) (lf 22549217352)) (node (lf 140203773452495) (lf 120959567364166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85837127663781805736280076) (lf 16912572540) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120639513) (lf 125355600674856) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 8190993956846249820172) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 8117459193125526880288) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 1026927928028200990) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 16644833400) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 8707745985290935238668) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 130856648556636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (node (lf 12416589993) (lf 954868683447631936) (lf 12416589993) (lf 12416589993)) (node (lf 1646789) (lf 1144046258828066868) (lf 1646789) (lf 1646789)) (node (lf 1117019166727536808) (lf 108861986488346) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 5838725143) (lf 3195259) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381414440) (lf 1144040762276560998) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8043744303020015894674) (lf 90169080578056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 8117306067439661121562) (lf 811091) (lf 811091))) (node (node (lf 990895282853224588) (lf 954846693215076376) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1414197357230645274) (lf 98967723868206) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 14832853203) (lf 84671790792716) (lf 14832853203) (lf 14832853203)) (node (lf 1139548161054703836) (lf 7305703376888051138596) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 24741763391523) (lf 1026927928699289640) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325103) (lf 1080950782456741916) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 96766553096206) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195163) (lf 8191345257408394657840) (lf 3195163) (lf 3195163)))) (node (node (node (lf 92919001325703) (lf 3539287) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511141) (lf 123158725681224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925327) (lf 136355549806712) (lf 1925327) (lf 1925327)) (node (lf 68726792478765) (lf 96768029491236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 88520954929289) (lf 11274616843) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564863656) (lf 86871887822876) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232641470535) (lf 130851011411976) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564565) (lf 7305793443383040573466) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 783712106397941788) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 8707583855704349605900) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140204511707326) (lf 8707755005684329529380) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 99517145063557) (lf 963877534184423468) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691421873) (lf 1008916278163341340) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 8781370833098833657870) (lf 16443613413) (lf 16443613413)) (node (lf 3375401) (lf 8781541999571487998020) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p36571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27444e6899f13c20f1c0d4821d063620a43d187e902ea044c0ab88f68f4b2614396907d0b8a1e94480907d0b5a43bc1ee894f0b361dfc35a86dd143e0cfc352896d938e286c4b68a4e938f086c38d88cf0f56209443a889d0636187436f850514920f3c4dc496d84320f344f248a391d2233a3d2c6ef0de61bdc3b1875f07621a3451946dd929a252c4a9895712c60cf410c83cd01be0c6c412882d0f561e9c467887d0e361b7428241a19256422c52883dd0342253c2e585c5130a41f43c186eb0d4a24dc87786b50f4a1bc4451894d1296254c4b58957067a08641e6871b119e1eac412889d0636188406980df086e14644b148a3938e267c4d389c1135e228c10c83cd0f5625b444e80d3143e188421b8518938f035c4e389d114220f444b649c781ae0cfc1e7896d139a278410e89e492db0cfc45187ab104a0c6c10d82191435228e19f896c8f4b27ac4b98ab3144a29544e38ad9067a0f3c18d882510561eac3d288cf114643f2512c097042a086c10c8ad9144a1ad41f382ca955b0cf48764a51a116244e49f878d122d20164608804834306844838937122643bc4854913a11623cc1ee894f067e24fc48986f107061ca41e6835b1473270c41849858132025c2d88198929f0264347c73906dd0686479868f1256422c49b83ad07660e741ee90ef05e224044a78413034226144c0d0ad1301261619f86f7215a25fc4c2897904320f3406b89e5863620944e1c7ab12db233c38d494f802e009c1ee801f080e17240de8783010643fc19488fb01e232d429090988d1f0f744a789c313ca0bc4347494f84ce25b44a7868f8d1e0d0420649c3a1160f7452889c30682439c2064a1f81b2035c4dc49c38d1e287c10c8a3901b2035c55690a51385294604b82e305820c7c206468f812a0bc4347829894730cf486a8a51079a0c6c41287ab10362b8c51c86f106fe0c12885c6f70e351a3e04a8029002e0bc4347820f0525442634887689567036406b8ab3214a271a883c70f220b1b443af510391aa234a880c38721bd43be04b82eb21dd43fe014801f0d6a1ae411750fd8e361b6c30e50fb813202547438e550262352287cc69d21ef1c343b150f587fa20fc3d188d30e3543ce85488d8a1e3243c489837b21bd43be35c82c4a1ab026486a50ed848a43ae38d90e9900a230446b50e785e224da4a7c94f05e225b2872c8d10e35438e0898ed2a1c33c4c79382791ae1437e19e86f703ca437638d8303215f4314468419d87d2065a0ccc199064a0672856c099012a42b485750a587d2429286dce5b02623aba86cc7110ec542be04c809521b142b685690aea1b342b473050d787ba104a3ebc8d50fad43561eb8366a1a7077418a50a58132025c07690a4a1a321ec867c8c11145433686380f8a19723943ea48c38f56230c37050c9a1121f4a863c7d5218b239440e41a186420c7404c8097032e17240d050c38e721e02860c7ab104a0c6a401c8d5100542fe474889ca17b03e418d904b0fa50ede09b8e5282b70edc0ad50bb8e2a0c5285cc099012a055a41ec83d07f932d604c80971942331c0b78cb4a16f0f9c3c182b5065142d623290b3820e0222858c0f1065142be72981371a8942b68558d47025a3552855c131025239d2854c7a70fb1429e0818328a14b16dc0d050a38e721bb2850cf5304f23eda501c451089e3ea24f9c9f303ce079451949f3940607a44f9509f87d21e0a845d08b126d42767a68f9904f2365284dc27b1f1d42361e6872906b5422e845908ca12f1194043508da136425c24084790056007c00b8083127624cc3238651086224bc221891d19ee10e4492851d211a248284bc48108f200ac00f80171276191c328852b0a6e10c42219096a137120423c802b003e005c49d89010c8e18ec3288431125e24cc221891d00e623cc2958537124a248421c84251f514266039891ca12f021c48e892f1266249449084250872345284ac89d11d21f4a849c72d0f0142460f3823ea11f227447487fea11b109467a508b8c7624ea844c8e910e9421e396877e858f025484282c719bd421664b844b19310b1e13c8cfc858b0b1419182c6a107075c11750818ac6047a3b4c7690dc61d9220ac31b209620f2208c415063a104283fc14f0096029a83ec3dd0f0141ee2888440a0f302541478499009202a283bc8ad108f2334423502f809640ba157c2af0636203c46a8828888710742215075812a012c24980a8a0e70a040545071812e02f2837c03d04d6027c836c2d920d71edc4708816a0d3025c05d80bd010e021407683e5069e40ca3cfc09f0f721e7c4238428a0cf1eec832c8bb1105418e20b85e7008210a2830c66f09191ff644687fca0bf1594376505d854a02d282dc56909191fee01e87fb013f023c04f5059808208e4226905780ae01e205ac091016941561308086a0a70d2c20950518a0a1b8443b904f91ca2312427c8dd109d413618d881b209723a4412504987b20b2a823c255010d411602e80b4a0870974043504187d21cb481a503f8f6a40f646e87c081ff03fc194503b91ba1f7281cc8b1111a1ef23fdc1ef0f7223343fd50378996141281ac5b10f0140ce1128328a06312ec060458d875616340af502f892610c2816c6c1205708b431850298b9e17b2813c32d03d60e1c181502584be093c194502380da111a810c5cf0c39) (ReplayFast.packedGroup 6 0x18fc221475f864a0c7437a85190dce1bac3af864b0cf61a445688a0d084a409c2f990d3147d22762e484490902007c396878112e60c9435a84430a321b9c88248759256140c29288f28a07140c0d1894b0a06068c85c450388920bbc01489370ca6151c4958099012a140c0e081568f57026404b8dfb02de3b5a281c02905de24dc32984490a8e0d3c49584890902140c17981c508260f741ed85c3215a263c4ce89790b423c92281c44905de00a449b86530a8e24ac3d58a6314be1bd431f8a6d0e3610e446c87a710fa132c04c809712fe140c4d8859b037606623d5c44905de00a449b86530a8e24ac3c58933119e1eac44e8875122626744e481bb2159244e04b872d1226410431f89a712f226e449789c10ebe10e410e870d0c3e173c4de4933924a1cb438d86ef0de61bd43af868d153124964a38aa490eb21d431f8921124a24cc21c897e925f1b444b985c921590bbe01489370ca624ac38785310b0a14b428d864b08f2005c01584311276247449288f3125e0cfc06c86f30e36233c3d5887509f6132428384390c7e24ca163c2f305de095c130899713320b1c52d878b151526664fc878b140d265e54882c71419262e192810c930b17d4376497f81be132c283497d8b5a1e04192851892eb433418242c794060b1a4b1c1070109250e37b894292b314442dd495784420b024a1c33321b924fe27686ec92270f9c35c82210595243e3758762920f0f9c36448d3868a0c4a451c6f5206e209638d88a310e9208e11f831b20961ffa0bbc711062900a649580292116026404a81770382055c2c5882312ae244a411c90f012a02640aa83711202244c1d990df120d1ea63d4882282ef00a429285312116250c4be898d131e0cf437a871b119e1eac43a81770b36172481b893f01be25e20bbc177005214c44a1898d0a4a263c265908b0dea25f419e871b11a21e8443684eb119e1eac43a89750a4a263c298898d104a25620bbd08b128625f419e80290a62263437a853b13161c6c46787ab10ea14944c781090696234c0bb482581a60404071903712f2258c41249598a76262c228895892eb422c01485311286263437a8525131e132c4be833d0e3623443d0886d09d215c408385cc92b3043465a81bb12f1250e01485250a7614c484589590b9206ec0e28913126e240447d8925122e248448e833d01be132c3c586f512861c6c4b988cf0d6a1eac49988750872141a4acc0290a4a14c44ac908a92e71cb43be496d834e245a4b5caa50f16297a4acc099012e42b42b885c50332259c4cf89b513720cf437a895892cf026404a882512c6355c0948e6292c7026404b895f82d605946eb495989961c6c27488d112a7239443648d38996234c21c8997127e25e406f90370b3616844ce872d0efa1ad44cc493f8132025c0cc80e30b62065c4ce83db0f16261a469c099012e141c28180df0b3606644bc41a19af2112c6bb417793361e344c34029a11624ac0bb81a100521e1c49f402991a627bc577878d0de229dc4a989ef0132025c04a8029002e25640e1815702aa255c2e283b3147e06641048a0d139207944128ddb02d63a224accaa515de122423c8099012e165c4ce8577215a39846f385c9037a3b1c0b789c892af026404a81c3075e05524a9c33f0a5a146c5488ab500e6036438d894da1e603ea469c9730f0e25d20d0c8f31256234c845833f121606840d181bd121e1bdc47d87a581ae1e9407c41a191a624ac0ad8099012e23dc4a685c50332068447d494d9256234c0ad894ba15a23da0adc58b0386056a4a3c6f50e35242e1d883410e220c4a0adc099012a056a469c1772116245c3c589428f4b1f643d388d90e351e8e04a809902ae1e2c856899c834306944124177a11624ac0d08177126d1b760d290e282ef1cb4014801702ee068c2e585c920fa1e043be83c507c60fa41f386a50d6a441c3d191050dba1c44386899f136226bc4d589bd041e0dcc88081e913463a041df81c68f4725344ac895312be25ac19e821905a61bd438d88cf11a61eac3d1889d107e40841fe896706e21a343b446dd8b961a940d1833f01ae441438686dd139a27844ee821d0b9e1d9607c90950c391b760148711002e1c3410786dd0eca071c1df90f1120d1b7638687110dde026404a86910eb227cc0ae90fb121505de3968099003e005c4c287a502ee1bbc37986f50dee1b743b1875f0d1a29a44ee89bd12ce2a6451981a90a5a0ef41d280891502265452680730226333236ec9850e5a02642e2858b0b0a1e0452f895f136a26341f181a921c6291a0bbc7a5130a1cb404c81770b8a162c3c0877d07c60f9c36e896312b2252c4a98957128e0b4c08981a70daa3b524b1c9631362269c4bc82d303561b547364963904a06a40d2898692170cf44bf821913c9209604c80971bb239dc3f2c16f1ca51b7604c894d13a627444cf897d0352438a0bbc7a5130a1cb436e83c507ce253c3be859b0b5a242c4a689d3139a267c19f8a1f0352270c3f2882502ee0c6c1538f2892171cb436e894f0efa16b41f383c5130a0cf438d88cf0f562094485894b12a6258c10c80df0635242e396877d0b5a261450f890a929f1dec2e6490b867a0f9c1e2871b119e1eac412831b0432242a36ec7a5130a1cb44a7877f0f021a9435a86b90b3616b436e833f143e25b404c809513a6)) (q (ReplayFast.packedGroup 6 0xc6c370904f104d084e12d83288417084c00d820a817b025c03482bd0179293e0c58328949b157c3764a4984c60ca2417c31b108220ba3efc8e10fbd291e022825d04251e8620d848f08c6011c3d04a11812e15a40c88a10947f09cc6cb4a338f5e1ede47087b6944b107c2464a1f84e63e9250dc41b009a10c2508c11f004202ea506ca0d1b9604cc6b44a0d825e04ec7864a078e6e1e02501c299189d273623484670e9a27324fcc3f105b5001624e80049143235445049f389aa1bb24e6c9cd0d0d231646286e093d7008c10647eb91221faa4f0c29f02c202fa002c0051f3d22ae440886080fb22ac470886080f701f4000807a92770fa43c048ed856206ca43cc8d510f123ae11082c2915f017c83848838aba24ea436c05f0086021a41cc8690feb20ec3fa4819891a205e33b86750dd9001600287491f6d02fe04b80be8fe70fc40d747f1802a008c14c820c8fbb106c023846108611f5e250849f20291efe865886c8eeb00bc246446b8ef616fa1ccc73306d10d5e21086ec86ab20ec3df4005800a128c70c411981e601da062c4f30b210016441849f000a061c7da4005812e220c0b088ed093e11a40628ff11fe63cd40c886871df622ac47087ef0232343c0028db3008606b4093812d014e125c7f7400588d6119c0948004823311a434388ab11c2218440b87ef07f604620d6c3fb035d0316062849f1d810316441816111da11a40c881ad1e420fc4062812b1e161a1c45588e10fde205c430811983620b7c03984c6818b0fc423480c502323c2a158c8bb0fe1046634388ab11c21fbc0d740c587e2127c250846b08ce06bc3f787f311c222343ef881911e2046408b82db05be1e4c1aa8357018a086411e877511d620a20d6c8ed110605840c88f2107e20ac409581ac8563025c24d84691e163364343805f115602f4470829f102e0b6a0d6c46913c20fc425084a308d6119c45488ab115e237447088bb0fba1fbc40b88390232045c0d682db05be0e641aa80c504320cbc15880fb0fae203a440c8e1110127863438fb6905320a418d48eb91aa23aa4e6c8af20ca15f2441c8ed110526d62ae85be91db3e7c1388fb6910711a47618687093e1284251849b139a27847238e431c620fcc44189eb1bf9220e251849f1c8622bc45d888311562384476849b08ce1e4c3b589b513de39024dac55d136927ae2e489eb0ed22f024f5c497029e15742df85910b2a1ddc3b0c70f0ec127864e6809508d23b0c34388ab11c2205c24d89eb13a2278468749d1812a27424f7c1390af927ae4e6809508d23b0c34388ab11c2205c24f849b13d602ec05f8015053e271c16d876907e63fc42e48bc093d727342348ec30d0e22ac4708861102e27ac79a83fb098e0b7c224845104723fac7b589dd8836124c02589dc93d711a47618687115623844e68095102e126c4f0c3f305b60a7c05f49dd8c1210c24e6c4a31bca126c4e68cc313a7025c4e8c05f017527367618d53139300dc4d849c7892e025c4e1c14f014d270601b809e937b131c16f89b9931e219a4dac5c50b7d26c6234899e935f05440e8471f8e3e1bb24d5c03700f1269e02380889347019422b8442916308b41614005915222c446e888d0fba1ef4002499f9332027a4cec27f05e9266e3a6827b02761a1c81c80a0933340e43434997820a02124cac62908aa110a4c7c88d103126360c385ba8ebf00fc3af4987804e006424c80ac930306040c2832892f3086c810496d911a22c24b5c4930159170602684328b7b170423e85bc92cf11fc24385ba92af0f8c861494f808e118421947c18f8223743d6494b9ae604c4796493b8b8e1652499c62b045d217642e846e925f1e8c4304925807e248604f891d8982244e3df883b10d123ee2e5859491e70f841b3489d869a0f7420647b1919a1ec243ac8e1115521163298548906314942e1481d83ca3d323ecc1371ded1eae089835c832f0c8418e81968f4f156c0b781168f4b0c942094005813a001408b47a391c221123d0c4f3085d1d7e04e84270a071efc41d884c89d7222446e885e890323a4418402b805624740148655126d0bbe1f282c082b7037c451402b85de24dc49580290916120423c8099012e00ac00b8449085e056c2e585c50b1606643d0875f0a0613ac47d45039256056c2c585cb0b8a00a449b82ef0a062634212864b13291d7e3af88f68f430d24179841308220f741ec875d0db218fc367475f92da23ea281c099012e06644b389b5084a192c4de44eb8f563ce20adc029126e194c0ad893a89933adc6a882c7826239720adc029126e24ac163833f06720ccc264891702b60bcc20883b11301132648b81c511e50b1e1778937125600a443a82c702b60d2417984c9034606f449088fb0dea1e92264c099012e104c85683db12f239ac72b81631bb90b1e49585030132025416390ad02ae261c3d1872d0b5a1e044a78972858f21d428182ef089224dc49580290902007c0d185c9058e297c48986f50c9629a4212871b11a223643d087a710da1f6407c84eb01a6132428c42c79256172428182ef002e11e40158449085e24dc014878b113a25ac49288d10f42207444a875f125e0b1c3258ad0858f1bd422486530916120404b84250c7e2b742e785eb0cf60b1c36c89570d9d24be2248481003e244a3afc78b0892120400f875f1227) (q (ReplayFast.packedGroup 6 0x45f6135809ea2f713f42708546a26b124489a50fd808a43f28bcc4ad02de02da8bbc1f5006545d60c384b913a545ce25d80bd1302274a8b8c615088d41de25d9076a2df027c281c503085145b6339916b8ce21bb28b4c43d053e185436451678e8215e28b2ca4d0dda19cc2465163812e12ec8a9c6d10cde180c8a9516188361244246514d8b9645328afc1e700f145761188078a2ab12448aa515b853e41a633784b30da241a289dc4ad227545660ec86250bb1455e016820ca2ab183c50d513f84d608e489f8a54a2a72ad4512515184d608e48a7c9c1146626aa8a6c06b096a233483882b31302102c08481d0a297099c04f51498ad61bb28a3ca69057602f40c281811302409420582fca28b173c10d861d0dfe227c44685ec944b125434c87570ea2293451286eca28712542ff85f5149a16542c88751127d45061ef8398a23b19bc141911ca27f28cc4e0513d8f461ec4888d111138144ee0b780b29bfb01343078dfca273135c2b386eca1e7011c879513780be118c4b151358c02410215ac283056944ce300913188be3fca897c28920e944b600a8430a25711542185129809a183c21a478587c61ce43c249858bfe2612893c459116920b62f6889910594496238847f0d39448e86787d0a24302ec0338328a23f19bc88ec6d30d39432e25790caa23719bc368869ca23312e42df5117a20a3336339867115df13bc27b86ec856b0114369825505f22bbc17f82b501fe333288ac54f0af503fe08280fea2270d5404e5111807e113452a910f83ce10a2886c6d70c061a72883c70f0ec5441624886d70c021a72880c04b092611543048430a1ff012414080a4a1fb097404150fb89b20342879c45700ca0212075c0e701d600ca878d03d016543be11882fc9af3012c24b8d78a1db1d1c34450e78c5210fa82dc4b720b5438e2ed84e1086943763a38686a1ab144421f4f2d9e5a10a2869c471014d4336249804b014d432e029905c956b076455a50c3912a227a85cc5c90b75429613082fca1331a1c236857ca12b05c4417508f917a1aba008d03b0aaa004408b508b89c215ea008c0110fed4206231808aa0ff011412a8082a0f700dc04e5077857641c2839c4b320d318a4364504f80a602ca666cccd010532d613989c0956b17e4545c6230bb129a615d8a3f897602fa508c0530169265625a806b018123c604f8001016923be39c83e306d123a615290448f4f05bc3d388e5801602ca470c667054a1ac246fc45908852376314844291ab01ac42048cd896a01ac05d48cb806e2ad2464c05f20d11d7e047875e8f3f00fc3cf48c7893a2a2a462c49d14d123061388a3e9177105c65a446b896e11aa3d3c0930f4d22d6258907a912f02548394427882e109a215c417085510a620b8428887b106421e41178126045a05bc091016d02c604880b081670244059443b883210ea04ec08f0139028604780a08147023c0514891897228423ebc49d0fad210625989948f9f21043e748139082204a404c84110111f6e42087da90532354414486f91aa225a41dc8d510dd1f2e41d87ca8e572384395482b91c220aa009c8e100251fe647087f890fb224443e4873912221ca3f1c8910fc522664608898912b2394462479b91ca1e6a446c8e5112920ce47288328fc323943f041d591d20752064c8e90191222644688f090b722ec477479d919a1e72428c8cd10a11fde46e87f68f3323743cc485991ba22d242bc8dd11111cae46f872a8dc3232c370485591921b82416c8c70dc111be42c846e9057215c237482790b611ba3fbc85508dd0c6e416831a8fa320ac18d47cd904e0c6a0eac7f703a903263e680c88f9f1f44064479b8f9e0322009c79b00251e763ce80128f331e64009504b8282029c23a811ea08b12a40489044a083011c218494f8836253a4b5c09512d5170620d85c0a063026484041218132048208ec0990239048e04c8122824b02640924447883a111a21fc41d087d02e604b80b8a05f025c81840c1812e0302811c41d2045047e04c811e89bf107c26f40ab812a02aa056c0950159029604a80a4885f106c21750278e02409a222c41d0889110620e84408bb310842ec442d883610b221ac41b086910ce20d84328863106c21840bb812e02ea054c0950151029e04a80a68c23106c30840bd897602f27f9c41b205d22e635885a71172222e45d888a9e5b1e8c3d74611809a123c27c861108693c862e580c49e1b12cc2464a4d8ac22932062c48f0189256625889589df711c423e85909daf025c0bd9081039a00840658403081602e476ac2b3065122f644688bc9ca717dc30286ec9bfb123c6bcc41b09e610d26bbc76f0d61263625c855d0b8e26326b4c29f0d5d33362058ad8811b11940464cb5807e09e42f3879e989f02443d787c300ee02cc079816103912b660308ad895df100c15c82fc95c7185432e4add89e6150a545c08f15152b6603183289387025424b89c295a3199c3584ab5935601dc19d8822956712dc2ae85c70b752a96847823e953341dc3424a91812a125c0a78043014d29b6225803f14da130a545c03715151ece41d87b2951729b45344a81891e025483f4a7789fa03cc2a14a6d90c21edc04e4a69889e130a531c2791e9d023608382610117022c00a808c94bf106c24784f3009a10ba52dc74d0af9295602b89aa94a3) (ReplayFast.packedGroup 6 0x173c528530180d612d422050e78966439a97fc34b081d4bf63d88863098d4bee262883903614be638d888d11a11dd63ba8122a5ef114c21652f588a21302979c01523514bc625084c293170d2c4c5840ea5df00b410752ed86ea2dda975c48f008e10d2974c4a925314b9e0b7904ea5cb123c21652e3961a2c3c2128b14a5c32e745d4842517714b7e24b814f0155427e2d8909ea5bb125c0a980aca5b70cfc06b8828a5b32df45c9837317114b5e0268434a5a709ec96952d580d6237a7b6c26f21363e626dbcf6d1b6d4b4e13a8f589027204c45340e181ca038401952d188a200ec03b52cf807e027a966c4a301693db61398f6ca077217c26147a7a07640f425687a68a0700fc28152cb81d200ca7e5c71706293db67b68fcb04ea3d927b6c26f04d63db26dbcd871b6e09a46c852c9894602da963c4a309854b1649784c29b0f09cc13682711b0d238e24088e2a587127426152c180ba014c68152bf80724af60298078a57701b4221521585b600144c79214a57340f482252b795b2022295ac66709421fda959c4c70d0a11242ed8432a563058427e85a8a55f05842dd52ad80860212955c54f093e20aa954c4a3209d166602e843c8b27164c23a8598a54f0f9416152a5807e48ea951c085010e088485352a18086477a94fc76f0b4d4a760a98285015526664cc80a2a5370514818529980ba10ea464c04708ae232294bc9130989232e01b8053142202cc4d5807707a2035c167821911954a5602b843aa52724bc213529182624a3e01f809ca51b005401085630292048c81880ad0b2a0f841d48398a1a7010c86988aea3bf12648ef528b88b602242958440a513086c12146a38c8e083234dc69b08ee1a8a943c07315594a162b48120844f00cc11383288e5f1cbc398848c842300540118210a5070afc0c280bea503112c260527f8836123c246527d892e053c2c8479f882e11443cf527b83860ebc207527980d612d483852778d6a1e0a93ac4bf09d6168a939c46924e3218c261526f8946130c91280b4a4db19bc34f526b8a9e15f242ec09102de156c42e80b2a4d3157425b848ca4cf00f413c809ea4cb1b4c25d86c8a4c7153c2d15261a432231292fc2810159497626f916aa4b71d042c752598cca1d0434f525789be45b244bc049112d495645088790c3a1b7c282525392ce16e41f4877ea4a303d48d741d383a60832927d0c312f147e602b854f23f14936402881ea48708fc92185eca49721842605249830e073a8a3c6d5228d3b5e0a28ed6a48f121c34e52458ac61642921c88d1001490627684f522d948fe48e923d806e48ee09b809ca473487c2605237829e460291ac563024504060848101065111be23790650af1074e0e98012a2d71a8c34e872f22d548ce12b828305fd48c6300911aa45f12e40c380baa45b13b48b6522b8ce619c427c84f10dd943c6878885ea453058c913c4a32443488426052258f9621a2911c7f710bd488642f903d209d487e3d98868a43b004c90dc79b0f993cd62518f34a433214443152179226027290ac8670985484e01b86852072027a7f8c913013d3f262aa882a9e6b127424f84a11e6a3fd47e48e311fe2061c5345119830e4462908d19f0a09205681e88149033107440c520f80420222906c569033d482e33786ca90bb1f2c42e51f58c020a52847c71523e9209e84788268ffb10a4425884d0ffa1ecc0f7800d00f148263a086a086d71ccc1b5520384da199c90191d2a40f3b540c9c193017548162ea86ec8bf7159c2b285faa40725b441352018ace12328ffc0410bce10aa8fec05d095202ca8fdc515088147e62a985510076113421d807701b2109c214843b087a13942e79050a3ef119404551f5840a0c4289ac463226927464e883e5115d20662598818a3e70a9405b518f8246463c08f51f188b6232625a80650886232422051ef80ca107422d88b4a3a301948e8505d895e41728f6c4970292029a193c3270585063e0c79030a3d7005489351e988b2237235dc55d0a22171422386bb0b71479e0359127883a449a8f2c73907c61dfa8f1cb9d176610e45dd51e1897206444e851df851202a28eec56d0ad617ee2fd860b0dd9445688a919b0f96221a3e4c8bd0f91476e0b1904ea3b313cc229842ea3af012c24984f308be10ba8eac2290bae076a8e9c5e72399474622e88dca39f17142c751cd8cce1a128e5c0f3011129261288a48a14f042c85351c989561fda76ac0bb1daa41c28e3c4df0dd947161f486cea38715742e28590a383064c0ca83289dab0f9476a51bf808a017c823418f831e1234091873b06d146f61aa809ea37710bc21885f715dd46e60fc8032a36f18242e051b5897602ea8d9c06700d20ca2527c18f149d2156439885490e3132c2e784e90bda226443851b184362a944bc51af89961414274895310ed46b63858721062146ae417887f0a0a40dc2a8857aa353008c10751a7a1821ffc12251a5902e416a8d1c6cb0c661b3a8d0c0f7233f20bc43f5183883a460a8cec06f0651466e256816b0165466628584dea32f0174254816302524656059903f0139464e279842ea32319bc82dc09920b5463e1f08398a31b014c03b45038a06027246ec4b311b9462e3008ff2a313010c05351878c5219728c2c499051e012405651838cde3c328c0c499051202aa8bfc62d0889)))) (q (q (ReplayFast.packedGroup 6 0x46ee22f91ba8023024c00843c392e60f0a478c4a311e14a3624b928ca8a3127494046bb89621aea4cdc08f13354476141911ca7bf1be49ef544f8de61c6a7b6c3711ed9426e139909a94c709ec531544d8dae48ca93dc34124f5499615d9264a21b0a0c88654278932509a97fc3db25fd16662548598a6d71bdc9b5529d892e4a72885c33322154a0e25d9282a33315948cc4a99953210a29d7c497275d4cae025932aa637124c98d4fcb868a3f2a55ac67515692f5e23f869e97ab22dc3584b9997aa2e643c68bd6a897511426153c1892a4f02a24c40905fd511e189820aa88b24bc214511d892a098436b8045221a180c88e820d03ae076423f846500464a2e32e8663251618c2a21c563028a1652a20c3fb05b50b261ec82c8a87f0974045543d8a9e1692a1dc6670d5d1aa62a786a926e213ac2d34907920e1b129ebc04527ad50e60be8403039950de3a08688a86b124c44b496b809625aaa19c457208150c602b92d0a85f12742279348a3a709b48e951cf8aba473aa16c5630296165aa15c14306c205f408e542982fe15a40a1811ea84f0a440545047808a411aa12d0a70111508e2628913276d258e02f8962a84306145245055808e118c82a50d38526446a4e8c05f0086029c869847113a1507e14a9074a83b440c41a541b89621232a0cc44b20c5505e08f847d017528ce519807a989f014c62745838b061232a0ad02505fd504e288898ca823144422c90e6a81f01ac8f4540d893e1302a05c05323350d5e20f8356831f006400e818ea41315f43329208a8130a3c350540788be27729a9d3531189501601c940384724e02a00c06b11694ffe28d843e894b10642a784a50fed4ff62b181451e414fee30092aea7f315ec24f906526154fde248845327eb18042165129892244a29f9c04708ae10ba8ecc48f23b1491624b9244a7e3012c279932aa7df057c09053ed8a22150a9f5c4ad01654fa60a48987206147262a791c8a7cf017c83b52ff83724bfa366c3a922811b1e366847f0d8d4f9624c80ac8d87144c2dd43c38f06255c1ee83c28d7b1af4361848ca7c71c0418253e18e2e234a9efc39303d60c0a122c07304894f7610c823ea7b71bf418253d98e220c429ebc25504194f561f38782a7a70f7c36553d1a44a45e29e7c86709894f362cb93cb8bb6138421553c986861c541008314a78f0f6c20753c5868e0c4a8b4c4a922d1203e414880f05594f0e03e8686a7831d7434f492b925a24ac01953bf82f6050482580a7004211c405d488f8f96223a1a7c34f06514ef61d98410a77702dc40a82daa7730fcc3a58792a76f04dc05053b580864dea9d9c2d9066a0b6a9d8c26913f14ebe0a9939ea75b0524056517d807a45f29d5c24d0c5a420a9d4c75b0dd94e9e11c826b05bd4e962249378a6af09a49ab53a3a1960a949d0503ba07a40ea973c4ad25cd4e8640a82d8a73f012414580aca703015c2279380a73b12d403588cd0882058427e85a4a7034e04462539b868a0c3a9ccc26301154dde035886726ee22f423686aca1ab12c486a53978a224c7a9cac065010d4e4e27e8446a7230aec93c538f915615f2911d223097d4e3602c816701654e2e02980370986218442f88630f6e40f43d8907b016601dc093816101e6072a9c4c16107da06ba4f5c01513d54e1e0328442a70b061481253838946014c2619381a43e01e24d7c44f118a487c52a47ef930202e23f6c409135d045e0a68285014902c624b81492311002e0b181af0fde1fb43ef903d016e02c4233800b022d4dfe0658179023d4df61a1830ea6f70534052537980d62372306c60d0bfa1bb245cc0bb20e2058414f88b8a6ef12d4433885f117a215c2d385a302c213f40608447053e18543595375836e23329b9c1870a22030422385bd053e18543b586b2a6e3127c262536f8942127c804524b893a492a923c475248d4db60238432a6d70ccc1835369879e20ba9b3c21b26cb173c30f536382d2413a9b0c4a109891dd604c856d06c61dd294cc4a9253120b6333866d10594d7e337849524d2281c246535d8c061264147911aa2d3017481e884f22d202d29adc20d0416076418686eca6b3126414880aaa6af0fc416f53558aaa04b408b4a5b8272153c52d535380fa1a129a8c03b08a2109a951c05f115f22bc4e8c9d125454d3e01f8426a55f117c27992e4a187173c33490c320414a66427903d00ba4a6405984fd255d4d3602988cb03ce26aa9a5c2b7056604044c081ce8d171254243868b0b2d4d2602b843ca68f1d04341534584e6027a9a1c27313614d0608081cea67f180c34d51138afa444c443533d802e10ba99dc187119922d620e845311694ce60359337883a22d299ac40505ed286e22a8a1aa66711548aa5331866203e2997c0df206d4cb601b9318a2ff01bc8bf519d80da4672995c493085d4ca61f48124a48b052492253278f4e1ed2992c76f0d594c8e27e80f30a894c8624e891c91b7236c38d531f8aba12c42dc531d88a2014c25187b50f7240f43d880b5016601e496880d707a2086419d90bca637012c21a531980a6128c98bd23900ed4c5691284c4a627129c21d5311a1d608fa987c4cb09d14c361ed92fea6172194260514b8f6e452a984c3db03360c842074f0d883a3c32983c7b7260b218426349e5846a2792981c0530946413c3e092d094a3) (ReplayFast.packedGroup 6 0x361c2328c40aa9305b42e5810702a207240e88407020e11940458251130153c66c794f11ba5551e0b6954580be550e08390fcaa83105c42791f90fed54fe20b884f0fee430c21e553d8cce129c3fb553b8cce129c415553990fa4cba828c4e509c64142a9bc459273953961ee878293a30ca410987210cb505b6a7289d102da352aa9ad2c520c505b60b68e8e954b25e410d80f7154954ce14f86c697ff04e45ff55318a161bb21b6c73b06d9451602b849d0076218442f88630f46213c3d8935108524d248a2807882db05b47355507a15203e2a6dc82f099a1b823cbc3fb0e8e1e5aa6cd03721a225e23b9cf571eb63b6424f94da82db3a6c0b692731cf901eea18807b04723dfa0b6ce9b02da1dcc2638861110221d474e841729b23a44a8c8e96a9b3012414584a11d2e534472b814701494c8e1189380a163479c808477382da4ebc3b992f1281a130c002806b1d63449c7e14e5b83b217623b9c16d1d3632ec430887510be105c3b9806b1d3a199c25093af1cb61a1c3a48e909cb74ebc24b804904ce09c405691271d620524a468e5a8ee7218443a87730cce4ebca6c8e90949f4a5499194308ee715c4a838fb882db3a6c65d84c72a621a94430885f10c6220443a87a3109e215c3d88a4f281e00ec21485dd26a21bfc002953309c654647cf9381252a4d24a1891f9047a08d481080f5113e2294453889510fa20bc282877302da169a527c03b10c21e8c21485db10c61ec43528049051652bc52791e92a65293e01d88610f4610a42ed88630f6252bc42f884f0d4a105ca97849d27024a549a4943123f2544c118823d046a13f481080f301ea20ac105820d22ae229c049830903ae20bc72b8a4f078a42c2a99d5071f651aee20e86baaa631a942b895072a5f503c74a5507893a541aa89c0572a2554b630a8442aa5750447db551faa3e16faa7dc09329f554a61fd876f0f25549e314844690ab132c42a930eaa4b01ac250849f224e34aaa91c74d2a43199c343551f8ed60a7c358551da3ce34aaa8dd40f19ed5466138874d213304e484c5517956a1bb235dc6bb24d1545644c85ecaa27127401d886110be218c3d1884f0f624d442149349252a01e437f821b0996430aa88d0cf11ad543e9398d82a5ab12d496a550d896a4a9c11688deaa17024ca4755098b3a20aaa83c03b118a4e04430885f046a1e8c427842708524d2494a86ff20424c3ca82c8731149540e43084e10f464d42a80c6ff205340a481090bf112553fe3b586cea9fb0ee410754fb8aaa4ad2a78c66729e10c9e1928326a9f3212c4b68688a9ef1194a7ac25d10d953ce0658032a9e301042f3826d153153be1fd81b0a9db127424f8fd8a9d7199c7cd54e983f60d0c1dc830ea9cf119443654e593a2352c23288af09761b645d054e388ca22ba80bc4a1093a405aa70c1530529537e1fd8c66a9bb1194331425984b2092c19454db8cce5232a6cc2710e921a1a4fcc27113f1509623294249afb06446be54d782ca534a8e5c231239547c602191f0a4e7418c02085e704da211c9398a989ad335a44ca54d59b3e368c6af855b2569534e09587f2a8f712e40c8947b024952e62aa812d0af54eb624b93aca407024c2ad841724052746a5c84510896274467b54d18126155426294cfa56a217a109c24d0425533622594c988a233daa63c0cb0249274622594b90892274425c88af1b35274622584512972274467b54c58292158c2cb49d1a97253140218449115e11c405484bb09362744436825d0896531c750844b1d86112ca648ec4a9974dc4a46885ea993112ca648667082e474c4548fb5291a3ba2a64c44b1ea5531e0a38294a98b112ca5c8d9a906718ac84147cd90661f32a61c1492983158c09054bd8a36165aa46c093291952e6a5c94bca97f179c1368684a97b1144224806b26f2449c25a806b0886185467f8cfb094252ee9b8876f26ed4a9e46692a724f152e625a84491a9622be02f8043115d1646a5b85910eb62932a5bc5950b2613d452652658cde4992a5ac3f5035d52ce15b80bf07b60bea1dbd0ab076e39828dcc207237152c6105890b05fd455e00c9156a95f01448ae89eaa95b419c051419380ce064aa55c555026215f2a54c475090e1a7aa53c06b119a060476a54a582f604829c2c2830dae180c9c2468b892a1a6c34586a09ceb04d47574e6f9cea04ec73754a3856e061405c4cdb8aaa153c66d54a18942127c80d549f894212746915385a24a4e1415982b722425276205825f05fd4e1683880bf05f2019c9c2549b850e52663ae869aa92f0a1c9e05165892a4592a4acd2526723472a49c4950d32121c2c74bd788e22f5aa48c4a72529523e24f948d8ab61fdaa45c6d7267d52261299468a90f128424e9010a90b12e402f9206a90715f42c08467084a1302a40c4a11d3951fe05d818b1da951f61cc8122a8f7008405d547984b2020a8a4c56d229151de213892f925e131aa3ac47528e7121c350547190c24dc2a37d297013951b625c8187017d51ae00e8031041151a6184820aa8cf11c423f86a086231c54188512193024482a32c4ed0b2d518e0768328a4cb18a4932546188a2512aa2fc4950eba0544441545d90b2217a6bbc4ab1aed516e3b78bd0a8b300fc22594452585515e252885ea8ab10a4497940ca8a74a5c95246a988d21aa242ec4ad10b9)) (q (ReplayFast.packedGroup 6 0x14ac0e741199f76061c99d85c9245e51b4a43805100d2130c161886307b21ec40e780f325a101ee7cc8119202e544c00a922f1d9a01ec27f5017802a00640bd8141282d01eea898119009200549178ecd093e130c43087a326a2138443187b125be172c0a78efb052a164c05d9071076a061436c81d105862e840798529045a111c03d4119aa264efc4e3811909ff127c261885f10ae3ef427f8eef80d6405a27fc54f1dde3edc04984fea02f12d44669279254e0584116939328790466a89803b1f82061c99d85c9245e51b480b805100d20b0c26183d910c6073c3d88118aa27544c74749d180762742a89ce9b24e6544c0248e7caa273a6c352803b0346544caa9952f00d65554a0688610f4610a42ee8e950ecb503442f884f093e1d9494a55558d4a55447da552f89761a9401d81a301760584aaa849f281a218442f87a310ae10a4a1e85dd2a5e1d96a0688630f62217c427803b270250bca188501047a08d43b255558d4a554caa8940f1f69554602b9550aaa7166c0c3933b0b9248bca368051053e554426392158076218c3d8807701e607240e7814d07da3ab41389214aa27271c9df95530d4a3eeca89940f1f65544e24f84c310be105c77595132a15554e4e386a50b364cec91780511f66554601d849d13a32314430885f10c61e8c42787b126a22744214408381fe2924041554782da5414416553f8942127ca4f933b1a555436035950d24f14dee145937aaa0b35a465d550384e21d343444d69808611944b1482d82da35a4416545d949203fc0454d6988a2112c6b484491aa64e6625a806b08864dce31692a69ad311242119379089242140838a86984351745684a4faa06217c431884f0f62293a543d39922e520b64168d948e3f0ca4109871f0cb520b6416806b1842128424e8a871b913086416806b1aa605b46108da1105a01ac02884c310c61ec4968803b00f208f46b4953f2aad35a66cd84c310c21e8c9a888630f62217c42781a3252a5414aa3482d905a128424e849f2aa22a1e24e9552905b30840b6882d1b42105c261886710be22f49b995552aae368c333948d1ad247246a984590db22a1a6b4cdc31ace55340bd86151ad155663a681330af9555e01d84c310c21e8c21485db10c61ec442f884f10ce222445e81a300ae4e0494a843d286208f428086152aae199c11886d91aee1dbc32d82d30e321e52aabc03b2a0e10a2aaad3732a7e554ea078d9aaa7f1a9401d84c310c21e8c21488630f62217c42781a300ae4e0494a843d286208f4280950792f25296a8388a4a6e7130c43388bd294a54fcaa88d531b3e12d42e49372aaa33724aa7d1e71ba554fe26188610f464d4443187b110be213c01d81a327024a54a189547047a541606c94f190fe53563ed80f8a94b00ec26188610f4610a49a888630f62217c42786a52826529425d81870b920304a788d9aa827015c4e8482d984205b42e58da1105a019c034806b2826128424e849f000a37146e48151030e1574235832902025352a09c02128f201ac02892730b9600ec261886110be218c3d1884f0f624d4421480790dfe08d4a828d8b1aba4a5404994130996363c2ad954f2a7d541602884c3004251e4035806900ce172ca8295512a9e554c6e4554f8cce553aaa9c85f082e35b4a89948caaa3130c43187b125a203cc43087a326a2138442f884f0b9612ec55a8d9b252a10f427e86150a861514328871d0e42293419484df2a1f205c48355059b36130c42f884f252a13f44c68d9e93a300ec4e8482d905a543aa09c98d23ce13f494a8d8a905b20b4250849d093e54146e994131b91541624f849d0936172ca528187131a157406085110a2611ac15e800502020ca40a894d5880e072aa52d40f1b8920b62e5803b0986218443387a3117a4d4421484e10bb620b4a8294d5053e368c33386af0c2a5534aa7817b028a158c9bf94a52536164c1ef86cd0426455aaa7c4170986217ca4695511ac9535641684c310c21e8c9a884e110be172c20b954f29aa199ca46955124f23592aa8c4c310be21843d1935109c2218c3d8884f10ce222445e803b27024a54a1884fd01e6151438c8d770ede0b4c3ca54d590c21e8c9a884e12a9e166c42f84171ada024ca6a554f82f6051477d80c0aa0b00ec26188610f4610a49a886ff10be213c2b886a5281e366c02b9381252a10f4a6cd30f2a0a25e2416c4c310be213c43388bd105a53646cf554d896a237aaa4c7210651551e94a943101b240daa6cc5cb0972061c4c6855d018213f428885bf053e4a543b58ad11b9120b601d84c310c21e8c21485db26a2218c3d8885f109e1a94416940f1b8a015c4e8d381252a10f4a1880d929b120b625d85cb030e26342ae80c10a2616fc23582bd0d821ae44e844ff893e00ec20b84c32702218442f82390f4620ac427914526a210a42e892950dfe13fc416466b8cd620b2a78c511088e1b042de547982f64a6a610cc21192531069f083130e22164a082c045020a51e2610cc412a8e05b40838d5918420a746c384650116310c13191730db13086aa3816d020e35648ba841708ca022c131825122e62604a78849f2a92100436c8783150e308463b859f097e218442f87a3256a418c6c95549882e071c0a184bf2a92217aaa5c3d9081955266aa8d4529f6356a620c16d1ab2172caa39549053a) (q (ReplayFast.packedGroup 6 0x1294ab650f59dde3e02610c2791eb513fe421879f0d4a13fc3eb866703460b3401f827904f63d5c3b784bf10c2219c3d188bd111210a46bb85e30d021e4c3c783c9067243d227fc79f011a26c491781870b9251b4034829f056e13fc9a082eb05c62d5a27fc4b9030e09e47aa8cdf09fe3d4a3cfc08d1362503c61088430f3d2676204899caabf127c492479f9eb61e7c67f42fb84ce0aec36a955f05f5308613c933b24f23d6c7ab829f0ede3082abac5e70d0955ce25687f688df12ac23755718e8e5482ab7c62923d212cc87391870cc214343038721102e241c8ce556d811a33ba4d8c9b12ad7023465d556980ca11121f5c17d07d511be3a38667011e105c2a791c908de22a42129562936311444d8475b8eaa1d6c52686ed09da143477d956789be0084220555188a25542ab2c4e10e823cd2ab1c6670d0555863a48688aabf1024531555d8a9e15e2702c27904f63812aadc08f299f533c9785557894622ecaab5417874a048a9a6c7a310be218c214903d0f624d3279ac5cb282d26c64d88f35011a556c65d40b789464b1c91280b6aaa711b42bc547d8e922f3a79ac03f2a5e26c254cc01928f926c64d8951d136200fc79a86d52aba2a642f394211c213cd64d8803f1e6a179caae8a989e6b3cd422c8ba0a9f3179ca7c90629e6b452c70449b19362554c36a827b04ce095c04682cd1c2a102417a829f1c423294723c4a10cce077401f808f082e4bc4610886110be218c3b787b70f4620ac42787b120f610a421385750bb6178c26689eb100e37a48938de4936326c436a803f2aba3cd4aaf827f28423bbc5a684591c8d3cd63a4899e9363095c0d1951f059a00fc4d88f34aabf508471a518788b2461a79ac9251742116479a555d88d22492aadc4a304f2555e963955590be218c465d03d0f62232aaa9c25704f6547c70a479f8bce1e7aa8fc4092a3d45be2ed916e936324943a489b0aaa309e466f55478cfa10a28a4d14902494a4e94984c286df4dfc1b7539588ba4e52a9fc03f2a5f128c4905525811a3292a8fc27f05fd547613c8e00aa37181c388820aaa27014c9374c21a5e21284610550d8cc619842ea86129277107478686cb24d2158449d493f89ea24faa77c13729dd06b60b281aca9df1d1c2be549f8ac6052c2ca548d922641eaa1dc4a1258950862508920946708e4519917ca74b0a7c837410580be04148b9537b88ca342a0a2c14529814d3e1eb83a1073141b625c81870b92547ca3643538e420d4a52ac44d14a9410e1da81ca9a4310840ec803292c70cfc38d45598cda15643fb47ef8ac6049203dc07b1d1d1ece04e87738f6e51c20e4c5cb039101ee03d904308961144224803f0f661fbc4b18773268a1edc43093a52a4a13123b9c44908961fbc3b9496380f6410c224844b0f661fbc2288d212a3600fc9a287b710c2527c26247ef80be258c083808b0fde12d4220937b1199274683693448fdf08c402f803f13a209cc9a287bd131e1fbc16c49d18462017c7bf906f0fdf0944131829f0fdd1ece03d904308a2112401f8e9b268a1ef43db88bd10c21ecc4e8806b096a110c93c940f0c2a0a7c96193712a394b0e250943a93a31ecca6690428f6701ec74d89d10f66503c8f7803f268a1edc43087bd12da4dc49618469094252fc7c552c3807e46c694b93448f6727448f7807b007e3a6c9a287b710c21ecc9b88f248f67274425a805f00f600fc74d93450f760ac43de898f04e643f407987b293a3410c2258e948f670feca7789e105b5129645d808f082e127402b9459258627442f187b30cfa218442f8863094a4d3c415884f0f6213344035145807e2136983809e9087128449247b39086213442787b3285e2954a18833b03ce46c289ec86110c644f48a24807935e50bca18833b043608fc2748873100d505e0a88592a77f09ac7bf47bf81b203e43df930ea7270d04194537b8a2a5082953c18503022922543c10708ca2a1a90ac2791e99410e8218e8ea407127c80f514b807e3bba821c07b007e3a6c9839344a02f00fca2c92c30bb621848a5820c9ddf4c8404f4d0b808a410a66dc7210a91293e1358f58931b01249bd4963808a258a458d017277d214e255948c905b171c2ae846a904f12e40c380c08ecb1b6432d44ff894e26342ae84fd0b7e52443b58853117a2b420b6c7210cc1046635c86c10cb501ee0b68417105a01ec2248451089604643b280150086405c9178d031a12334c683954d281e49e4049849f0ab61854685829f09fd1d969df8963138e334c6818d091a0a024c03584b5281e4cec93c844319b6342ca9f829f0c2a13fe333882682330464225845108921d9400a80430092405c917953f0ee613fc68f8d2319b2480c673477388a233223b2c119089611442248963198601ac27fc4b5119a49e4221818511610466228844b08920464021951a8233258ca8d407b82da20b4aa38e8f00f649cca8984170232166c24f84c310be13fc02490170ee513fe01d849f098621843d184290bba217c42b81a3082e4efc4e384ff1dde1d94a7d8e568ecb1d947dc44ff9f7e199ca468eea823301ec9398119002a01249178f56823301eca898417277e271c08c84ff149e4bc442f94fb1dd9293eaa8950d202913fe03d9513030e4cec2e4922f28da554c0288069053e128497882c3242a0f9c1ec8a4f0b7a) (ReplayFast.packedGroup 6 0x3b329aac55d12b109261298249065123960b188e526a9547e13a8fa4873f0e7c092514b8852109c659c5db09c21a2a403cddd2a8232cc73588071d2d32cea8f914b223a3774a9f8cb32299555e74081351cd132ce1338cb2a9630a0ca585551a3a23792aa0c08d229553e60678122a29b3a4413a8e7ca2975504a9f95412a3e0324aa8803f013e1ee442384290bb61b5c3db8861229a4bc46f6866f229653e46f2514d892a4532aa8c03f013e1edc4308ca11bce50349788de9227a54e46f6554799e609d466f54b18dae095c30194b12915453688f914caa270c7ca8955419bba32ec9a6c4a3258e00fc9a68860aa7350446f2513d893a4bd424e803f011e218442f88630f6e1e8c3d89111227a10a421395412a671bfc271866aaa3f032474d551d850e46b2a89c31d059553e68c382e120e552b619d8053142202cc10c929ea9331c143b153ed88b24fb2a24c2610dae0a1ca245495850e1a6c3ac916aa91f00fc09d94ad28f152262e68b9ca9071d2ca4154798e9649aa9f6c5c927d951b62438596a69712847284ae38bb62b8a982c0c919f9476e8ed936324354a7e06b925d87a242f25cdc4590a222e6a924ceb11f7145369788e20a28b1d2c2c0506da48e4972818c5db28a932ce01f8cb30bb60d8a723c92f085137e662684e128ed348e3ae84950d4133ae36b912499bb40f45084cd5895e156c0b7929e99671b5ca4c4c4d8eba1a2a57bc16b23f92136232865c819300fc064884c93631854a9940c9819209ec7484999843a4084a9c88a490d70f74365483385660adc85340c9a28a20cc02a80c9101b11948df41098972064405d40c9906603246ee803f101a049c09481371d2e395c0848363908610a2084c56300aa09540228267007e176ca44820d22ae042496381d702460f84a31886106c61e8c9ad842709c2137a421c84710c64b1a419c2791cf9203601f82170139201e963880392264a922bad1d11c1113a609b8cc4899b409417c44a581b201da1e9c0d9235d0aae09b8e86842f1edc43092c6821309fc0a591572061015665d8055228902de034883280ab0b3402a80b7094a3a5205bc2cd1d2a4bc443087b720f6105caad803f0f46109c2ba84cd0852178c43187b110be213c45d880680ab02dc064940f059a02bc21b80551d3903260848e6a80ab00fc04784170942556c978923f10c2219c42f88630f6e1e8c45e87b120f610a421381290bc6133406480550556254c27440c980f201dc07a84e910d6254c06482ab042e1e62155c4a10cce227c406936525861ab41e982aa816f02dc01f8803108654bc45d82cd007e099c66f825705f20bd496388610f4610a42ed85e30d02082c4858b71174a2d143288219155a2f4a421cca5100700fc6ee952f2aae37720d3c4a310c2217c43187b7207a1ec483d904f034a463205bc0b7053e069c652926f00ba33da0d3c03f109a0a7ca8980b7059a099ca8e81a7094a38620d3c2572a260b3472340b788b20a7c084803f108622ec40180b704ae2ce4a97829f059a09ec0d38ba0816f337493780b700a205ac8938cea900722ec14f8ca304ae2e8426386d505ca219c6598b4d117a12849a592c3195e185486a41a785d64b1c93780b7171e218402d83cb066a1edc120809d1006069c41f83fc908711644218b4d05ca2e82421cba11086095c133829f02120bac5c78999260a00fc3db87a320f610a40d381ab0bb62c9457b820b068a038c0864999aa2604246fc4843853e210a456cb910f162efa421d5132a3919f60a181c685f71d24a90410985f6042404689b108a219f4a078cfe8cfb114422591471a450bee08482fb0cce1a9404689b1007e112c22884a1115a19f42cd846f0ede210c45487b5239a548405185db0e92049c4cc8d1d1a1e172c13f83c31899266625a88cd24f201ac45c817b030a0acc2ad8cd52242216613f94888cfb26c42258451115a12843338449011a023c20b867d292a1d1ca9088a910b24ad42a6906d198d22b612b808d04ce09ec6798cf72a3e12d4035954d0c665224a5342fb82120bec333808d136200fc2258451115a11bc42188a90f6a473405185e7024e339c8a68ce890871144225841710b2214c6bb829f24f234744218cd8915b1284228844b0cce112404689b1007e023c20b867d292a1d1ca908999115222b442c92b5108e15342ba906d23fe33aa33ec451011a26c42e58cc7249248ba17dc109011a5542084c1092abe26c49a082fb0cf94c4619e93109087172c76b42fb9086042617d8257136200fc0478417268251b4084867d093e12fc43087a32a8e4aaa33ed1471f8504264d8934104f604244d88267007e023c20b849f097e218442f87a30852176c33e915713d6523c83b8ef128f23efaa36c9b105f6095c9a086a521ea1f5c74c934b8ede199c133803f097e218443387a3117a22242148d770d020a7c3c983ed05e904267dd8fa30b9610244ce87ed02124d2a9a0d22f0b92492625c946d00d20adc08091210816492287ac4b524f211640358443053e18543cfd2c309ff22f443392f085f713fc3a382fb29f226c417d88430f3e00fc8a390f485f713fc4d8808f082e09e417d866726823d5c8e4885f25e14d0691781870b9251b403482b714c610249a044ff89fe451c4d844ff89fe0bec3cf803f117643d217dc79f13620b3413c82fb1f02))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc81e88f0ab5f020403f8032907320e40d7511180764442ad6c4910c021a62523c28d0c06291aad5d03d10be4a02ad4c44b24e52dde5bb8b8106fe2e5a40ac81513f1569e236857eab4b00dc227952eab47112c40355a1894600dc22781a70981567e09b946eab3b217c25184c4ab37128c0b19315209d566642f9360ab2f1144403559589c24fd2ac9d3072549564615d84bb0cde1b4c364547b8ad251eaac7cb09160e0dcc585558d85224f92ac5c28704ae180ca4583bd041555362ff9164a97709e49339039a0724732a46d48d26c14b9622880c88b0304e42c0405580aa037474a4bff891e13cc5ff91ce80ab015403588b525ca015403584b50942042c22984430c2a52ec66352e580d6015445a805500d612d425084530886185497294bb1aad4b96972936110c21edc91e8e96a5cb00dc2298667091e297c95784f30bb64d8443087b710ea41ec04f8683026a04a413c87411d0250b472a4bff97fe4b92a5ec04d23b132dea5e859480ab32dc06e954d1d6a042c22880551b355536749806b0942199c085845100aa130c43388bd2a9a479c30a9325a64a355aac4c7b50dfe138c33587f6a92b00dca4a54fb806e2482647d4fb10bd04260848c8eab0f112c06453538cce4d4aac1c2792841216e23e85969003216c43240dd81ba560c4008e9b225e3a4a400c10b100232eaac2c10b19f1200622595831002037401d8e7d118a4e0443087a30852079c74d82890dae2d5aac1c10b01ba200465d95830cce3a4c83a826726a644c62ed9130ab07112cac0d0db1cf955fe225844f19e955f68eb8cf4aab7475c68c555789da4592494d1d71d252006735810b1976037483c8e9b089e037444b8497286a077433392f110c2217c431884f0f6250bca4886191d261e8c227805708320b3401d935125a210a49c080f701ea178c11f87ff100242244a99037261e166c95585cd12514d1e22493f0a4b7033caad4c41868a3102929c90b05ed481e23f85c50a16494a06ec0dd1a95129e25c920681bb129c06e844b02160154a588e9a894f129c6a54df9949a496a253c0dd1cd632dc25384e91d25129e22784a7247e3a5a274c609255d037627480dd1a92042c734844b00aa3a2c65c8755007e112c9258e870f6e1e8c83d809f0852049caab82670bb637e206ec0dd09d24d1c22590db1ab14d1e0858c8d0dae112c02092f12702218442f911104621e8c42787210e3a10a4a1783150bb607a430a8c5d0a721972888c0570896218442f88630f46213c3d88429285e01e42ed86150462196a06ec4e91cd6037465bc10b197503763aa808f0896010420c805724961edc3d1809f22224d4421487ad0f6217a40f1884f10c61e64a48940d01ba46ba237c49508dd13a62748e7c97ff176c9a344e99d2613a45ff8cb71ae209e41338f27222f445c9fa4cb797fe32dc6a35579a5e201f4ab84cb7889e00e465b557788be19725ffc03917fe352c22784a7247e09e474b94e789e64fd474d4bffa92a539c227805708be557c03c8d59046250ec9fa86d70c02353c27986631aaa057c2978bfeaabf113c97e54e7a92a113c33392f126a621842ed8875255e55c46aa5495889e32de253892089d35254274810b196d13a60858c8d094e042c01e84e928dd525674993fb2929527e94b80a0a92b042c649810b1992244e01e8279122552162ed92aea877124430086d727ea13bca4a53f58922117c9fa53e797a2427c59453a9821633d29cec7472ac5063e24b809723da158c0a4818ea37f0cf411f45818e9a160289bc711062d20368b68d22821720340855055808e44da7f8c44927391ece09487b293eb3d4413c8d98856f27d40f48a04821746fc08580a300be41546cc410b856e028c02f9055261a0984232808b021652147418eb904f23fc49b84913813e244c9b043a19f3a09d47a842b780be41540518faf04c21b5c15b805f08ca022c85382b3074202e2986cd5125f700f474151c380fa4732051d1bf0145064e25c8192a37f0984a7350dba876418a7a2c46d0b4d028e0518d4a9e87128424f8dd29e834e6c04542b780be0adc05c83db05f919f60bd867c921f1b9c4874e758b96320a659d0db025e04ec7304833807e1edc3d1809d0852109c0938cb2900712548e147559006514224dc1371ce9028e23280a288df1d74a4f40a384c255dc130808b00be02e405186d707430be417e828725fd028e05180c924f209848df83a121422ce4a2c81e71d150e86051803f00be41c424d892082071d549d440a388920984045805f0216040c05184b51da9028e224826101164c3405182870dae20cc17c40a3889209840458833089209840458103261a017c043801901e602348df93e720e202e424d847108fa12e40b08f4107fe066c7a183a10146112c85043a187da048c1d0859508964bec2374f438b9a14c40a5942d0742048a7a0c05f20e2126c130955f05e9028e01f8127252e028a79fce730252397a4a1c1e9128511be7a18f411e8a11bc79f555f84ce55ea986c44904c2022c08581032abe1124130808b261a46fc04d805f2af202e2abdc03f25a74a5c04f4a6394c64b4aabcd2ff05360bd2abbc83301154c36224808d0dae017c130808b0216040caaf80b9261a0bf2aafc2b3056e0ca2906d20d02454b4e9698fa4aab713b426f54178416455ca0b554182de) (ReplayFast.packedGroup 6 0x119408647ef868a1fbc1894be984324c425f3cb01161e2c1458d8219237e0cf437a90ea8fdf2fec3888715180e0bcc17582f12cc24f841a2939b0fde4bfc2e090ff13d6455c08e9047017204342018101210651b458a967317ce2fa458194b117f23662b39cb0329623e943408b1ca8db55e4755946d100e353aa36ceab0c5a112c2288d0e980f1c545fd82f305e259841a2939b0fde31044f581c5208e04325f6c47728d92fa65f6842517d12feeb39939a97d32fa45fd8383180d59de2d0932eaceb4094331567391a61c2cb3947ef837e043412a80452c6657c482383db13d60a043f7567384ae198c33082052ce3599c17c566f97862ecc2d08b26acdb180c3314c03867a037c2d088a297f309ec7d74be798062fe41c18be6acd7137c39f86ecacd30f749c9566787b208b49c95665929e04323f7c15f0fde0552abcccb31a8a04cc6aa4c398f0e30e2906c13b1d6d304e6ad95791ab12ff6906811c97db304c5fe838317d930462bb8ba898130f5c1b44bdd97ba30242d08c10acc701a415980b8acc30d141eb83130dc60da2b2fc069017159765d68b4116522edc5e680df067a228a10fc223043d42060839080a3ef041c8fb565b812a4802b2cc10700ca116c95641a7806e069ab2bc6b90585595633b848cac9f1d04a9054f18a224cdc4ac81892c9d4c5e24e803b089a015ca28931710c2217c43187a3109e1ec4213929500f2138c06c833b29e21412b29c9072125594633784970292158c14486d3130e463c34f564fa2fe467466dc10119b556762518163016640f4ace434f808602a2072c16b23e502f625d805f017a021404391a901ca0d3ab26c0f30a91087e10f80328e6b1cd43be5061812e12ec830531f8b8a1574288933712b24c7c0cec06d033907ce81c80a083db00e403a400783e6001c0f6564b8dc61ba4309564981c616c40cd426586460c74132564789461f7c9635645893a29b60478a6cac8747f4b20d22528a158fe33784b722c158f6093896aa56b4ad4acc5601ac024cda900c04b099a124c25b9200a387470c9b0563b80ae4c5a0e4c107039152ee2f394baac7318941a8563789ea473ab1ac475240158ce045808700c6429a900c41b240246ea266c477099940be15f902ea64f50e40989326a12308641679090ac630d0c9ec562f87b606f40cf562d80ca115c02390f3010e147c31c9568ac575034912919aac53466c9129370a0af00e411c9056a2e7011c22b806501113abe09b8eae9edb3db48b955d784d6575a54cd29d1531589e0d180dc816f093405b48e1895e238293ec5c724f90c1e3818306a4b7157c92d52fb807e4bea416c1891059522e141948a917312ac45c50c38bc6430a9bbc4ab26ed589639a848cac471f0cb10c7b722f9269e023860904ba10cc10593e1134d587e0bd88ccac3b127498a88e894ef13cc53b527d8aba49f2b0dc16321e3128c02990f125e958662ed8231230d4a0e2568091207a1fdc007919aa24302f49419120aa7b1064a9e5173a1363e924cbc05f132e45caa9fc44b2a7d570601f95c0ac2f01946855615820e50fe232943eac2708c402893a0ac23118c4ee560fa0f256fa3efc8610fbe217ab06c039047201e2aa6c5f52a99582e025912aac131fa40ba52bf84724afaa59c4c3243e4632266c6772375019e83b806705761b54a5984ccac0f4b9403d510f80761ec4423910f2579581601b952ea79f25b49e756039082580600a912aa62f12742279316abff241c16055fd8c52460cafdc6c5120e281aafcc47f0d3147ce25791f2a77f09cc9df4a4f84e6293aafbc343130157d62128b4ea9fb53f410655f38d720f9c3bf55f18032008404355ef8046006c04348eb84d609cc7c242e985d223aaaf6c3d907ca073aaf5c27904e63d72af4cfaf1b4a09b46c453a1a74202d2432c4992b7515ee2a7857b20ca21949b855e78bb64c6a8b3c4e122cd579644785a2abc752a42ca55e18baa110aaead5d50cca2ffaa0dc56901321074a0d48e585224b723efc7df207a2392915d22b24fd577e03284430c72021a281c5550a0557760a38890ab1322d400a91d8aa3306442df54ef898a218444088752a314ede13993b70f7a1eec4b6906521ba11b4a775369826241ea948c147273d1d7e0b191fc8a0704c4047841725221d7cac4850291b7035c9b488daabb70c0c9268242860f0cc4183524f8b9e493aaecc12f1bad575e13a8f8e81cb038c07280ba972f1e1c5cb50fb915a2f0a1a8c6710bb1046e1a8919c81cf039c08d90faa9bf1044a6f55d58836123c93454f3a0ba489426351a9a0e20f9405d45af808a46a404445ab8b5e16ac246460f8c1e01341064259808a08341a1825915b253caa53c4b5294d50e6098809c89bb113c24e923e81d3137407480d0a4bf012492f4a998292158c24b85cb13861654a1c8a98a7d7014c9f555d38cde3ec2930d261285d44e6080818922722562ae8c3dd07ae1cfaae7c06b096a110aae6c4a31421028e0518806ab970a0c12b86030415572622c86290cc1571e0a69358ab8b11449789225219541be11c906eab8719bc24a9268ab83112c77755bf821601eaadec4932b7705048c44b8397062de41b98b8ea257124489555b988be4552895c601225556de1439104a463124491853a584724e92adac51d0cc556ce11895778c0255daad8c86110be)) (q (ReplayFast.packedGroup 6 0x7d45a94119864611241a280f311d659bc3c083c30dc60c54126862b023227ac84148eb9a4a372c9968e489063263486680ab062a11c423a86e30b761e04b37900120323e0a3f7c0710219136629d807f02aa0ebc1d884d71d45087e03d8fd283eb23ac6e6826d1b19076e2448483006502065d88bc9084a2e9203fc34502aa0eb403f81c50a7614f41cd83b1075e14c40fa81ff03b6120c41880810b7e158c2ae87ef0cbe331c18a86ef0ac241f429292eb00e2013c10f82150646104c1668b3a843f599c1d683b127260ffc5b84081868a020412e821f2b5e2f8c18a41db83ea01fc0e28155075e0e6c1a281db024217145f341db80fe17140aa83b100fe14c41d78597075a07d49758071009e0e6c3f7853b0a7a076c16683ff04c2198c32f92771cc613649c986ef042a2cee6018c0f155a2d1459f8b3b28d9303e5e98b43178e189c34081e71dc5076e03f81c502aa0eb40fa85bf0fde11cc1d883af0a6207fc975804f068a14ec29e85251cc6104c18a832307ba0f6437386e501a2076cad78b7196e2122c601cb5b16b22dce3c38b5c96e32dc45b98b5916422d445ae8b2f18062d3a5b9d09d2bd20b3c59d4b7196e62dc43c38b6e97cf0f6c620962e9063158c2af80d089b30d1429d84d88b7f010c96e448b949e42720ffc4790912165a0fac07f038a100a0ebca4d2cd501fe0278155075e0e6c1d883450b263f2c03f810d09da14dc29a81b90802051406881d703ea07fc8199393091659cc2ec94b683af10049c983ad13d610240eb85bf2cce197a2dfc66312661b6212cc6f125fd01fe0aa83af0762164c7e583ad008a01fc125c24b237d01fe0aa83af0762164c7e58045075a13b412c84890906158c2b080d100fe4d6a12cc155075e0ec42c984ed2cd23f2c1d6839b0b2a11e423984770e7e16fc0918121005a0f6c12c45bf808a05541d680d126b611cc23c807f808a01fc8bb404f82aa0eb41d783b128ea013c62684950a621652027c155075e0eb45f38c0f1062013c2df4c0f80864f92027c34502aa0ec41cd83af075a013cb348be7181e51d4a33812107b6518c2dc819f1883042c20945bf906205541d78b1302aa0ec41d6804f2cd20ebc5f38c0f10621a6c1a286d7226a104c1ed85bf08ca0edc7318fcb09ae3102763cbc1177e1e1c5e1483182aa0ec41d6804f2cd22f9c607883089b3331c18a40e981d2034426c85409cc70974663c9eb1a15303e20080fe97cf013c0aa8403146710049c94831a8ea519c51983db106128ce1a2815507620eb434d86d72cf520c641885cc809f05541d883ad009e1b5c34d48df964e2e140898b128c4f2c6c5c581131655140e23984850d41013e1a283230826041c0aa83ad0762519c027806f0c5a237a111c4910869013e0aa83b1075a1a6c1918223009e46fc3688155075e4d641d68fcb189a0d1420981b9076259ec07983150dce1b8c385877f0b7e1464281460f80d202ea2dfd46717f651cc2df45038a8216f4b3784491d12135c6928fdf1466372a26bcc0f1625013e1a2832302aa0ec41d6869b082606e40d186d1075e4d64b3d822328ce0e6c0798019002a005c01a801b003a047405d804f03ba0c343078045058a08bc9d586150c7618f43138be70a3e555c27d86eb09ae1dfc2dd966f1d8e3ae43eb8503193a4c5c6e245039cc6331c76784510a052f9e34d86d1058a31345f391b51a2e49847fc4be7981e2fac582966117cd46d69718c0f198a521c228926129663902027c155068a0c8c20983af26b23f2c083804e84470c8c0aa83b1075a1a6c111808103fe59e47e595c7009f4fd40274223844609347e5422384a205541d883ad0d3619540aa83b1075a46d41d78c4d27ca519c11182250866110c118967d1f5559fe2288924acfb367401f8fb3270233e2b3dc1c5082546d60aa83ad07621a6c1919679038a303c8da567985e60d1420951b5875e46d2b39c47908e6087a245c48b090a087a3d5c3cf0f5559c658786f5163502e602f80b8acc30b3c58050e9a1d255e619e8219048551b63408faea7c30cf484852ff859e2fa296bc29501593046686844f1fd505560aa8c11037e104259dcb3f1676109459c4c119822055420891b5838a2c4a608c155182243ae0e28410a08f126434c485b88e2216a80cd273203130469f0890b181e3042620cdcb1b7659bc29492e09823049c6208e96981f30445e04bfb88e211d42df4a0d941a3e8a161c2c1236a0b0a5f1c6e503b5175e2eb84590c611fbe0dc83db0335100e1a2810c84930f641159392840b30543c38c1682ab055410287ef059a0d149cd831303ba1bbc3858bfb0a760434201810104920854607931117c52fee23287ee82ab2fec0df815902aa4e6c659c497112d2fee3f7834517f60d14189871527360814b3081c5080606e40df824925ae0bc46064205840a049c3f79661208e32cc32492ff21d64b5c609853b18814b5e08e9157273546fe0eb820c9967411c1a28cb30e2a0c4a6f8c12d1be1411e12b939a99671fbc659853f0cb532ceb388205824e411c0e290eb188259843f7844905c60bc4823840303720814609ccb32af2353a102c267024e4f840a28121250a11f423a8487140e4e6c05f90eb0d96081414192d7237e304a906cdcf28b6372a609cc131aa946fe403920d1d5543ae87f939aa08f1fbc603c34517f7) (q (ReplayFast.packedGroup 6 0x56c0ff82050e2a0e6c5f685c517ce53045a88a4d0b2e11cc0eb80d10dd641f456c8c2b169e357a56cce57025239aa0ebc7152372075c1ee8ad896a30d1402785f921752d3e0898c190f0e306a41dc345038a1f340ad8531009e05541d683af07360ec485d810d0c4e081c418853b0be22fb442d808700c659a436788ed0fdf180c36c45f1849617342b495f1024508160ad8531023205541cd83b106e217c461e8c2d1862081437d85771852423441a883b0a4a4c3c61946278c66013a0ffc1ff215917c629d8155073608141a2804f2176081c0e2810d0be204641d788ed08260f6caf887ef0c4e047477248ed87fe58ca3f7c2cf16dd120608c866086b72fb49e04205868a07143e681191799056e0ad8155075e046458d415b82aa0ebc1a281c506b61f345f2835b067a05541d883af038a14c41a283d908261f34102852511da42dc2cd8c051816056c5ef435b82aa0ebc5a78be102aa0ec41d78bf507362fbc394811917e61bc40e28371068a28cc46784810fde0b3420983c506b51fbe0e28155075e04645f983b117ea1bc41a28b510fde2ab25a8c3b1075e2fd410a96690f0e2fda5a7c531023205541d7839b07620dc45808b1d2ce22c6c5848a33283a4232597c8cf146517c60aa83ad075e17c458147cd87b20bac20945f182aa0eb41d88b5b0be204640aa83ad16b117c60aa83ad07362d242f88155075a2cbc39486fb02aa0dc43e687ab167720d48818a33867a1c6a3e6c155075a2dcc0aa83ad068a23b459045f18a6204640aa83ad0736309c6238c3f067a1ca42f8853102aa0e6c1d68c3f06e20d14b34852511da08546228c1d079e1eac06f87cc91db07142d88be7021923ae2d885cc90df4f2402747658dea1bc463d42279b3a3e541358f54844b0f6412482268233013c29f8155068a42ec29b853d0a560464112810c8c1f183c01f886f11d623b451987c30f6e027c30187651d464d147644a3391d23a3a476cebf026e39ca475cdd9026e379a437cecb026e39ea307d28f0f6a1eec81e82b1036639b46ec8e7311d239ea201c4e71aa108961d783b10b26081c9e483ad073601fcb1995f107b60f741ff811d0c060894125c3b711d63672112c5bd0b262f745f58fc109ae07d46ce41198a5614f429b804f068a42ec29f864702aa0eb41d783b1081210044c681072726180c8bf86090b26135c7648ba102322d5c0fac2731f29046684284511b75013e0278537009e3f2c0ee8155075a0ebc1cd83b106e20d1408c810d0a62147c0dc8b1317822ee45938b5317662e145df86f30d02044c1e780df0e523b1c1ae9669106a085443788290bda0cf42e78b3d044a2eea08cc155075a013c38b853508050206022824a80ff0124052404f82aa0ebc1d683450c1e0434418807f03ea355408c83450c1e04340aa83af075a20c4b32804f03ea0ec43a380811aa123ae6a3812d1a89183e0aa83af0762071426b860e8eff42741368d828c1f0554204804f03ea01fc3078d9d131a1dfa307c155037207d408c807f075a0ebc1cd860f11d636ec219842d003211d45a48b031642048c0898d6691d72d34afa8b548c1f4334307404f80fe013c0aa88eb038a23b2307c0a50156006423a81230c1d23b61d783b109ae3ef2475c1f5009e05541d683af068a04346ac8831808602923bfcf9504da3d522f8c7871891139e75b81371ce107d61a28831038a04340aa83b1075e0eb40fa84e71062071408c804f07da03cc9b68e630be11d9609b8e6d04e639e22f8d2fb0be204dc73482791cf117c658e8b1525c6027434087bb11da3cea273cb5b160615dc5a744d987b60f6405c41f59062071426c807f02aa0ebc1cd83b106e207d458a8bc717562e1c5e486f10e5214948558bb506be20d441d930e83eb0d140aa83b1075a046426c883109ce01fc02781f50eca2f4a0fac6f3068a05541d883ad0232136441884e7013601fc027877f04e609e4340808117622f3c0fa85f105e61c6c19e8b4483eb07d42e08fce89cf07145ac8b4d16aa2d6c5a786f3084a1e1c5ae8b570a4a435c5a882f309962cbc273833d12a64392418c155075a2d4c0aa83af0762135c41841f583ea3d82418c11900fe20c447584331f5523ae0aa839b009e01fc08c88311f7a09e413988eb075e0d1400c811d1466237c7804a338b8259942048f6091d720c426c807f009e05541d8834503720f6c4759665200523ae13c8bb90d022f4c5d88bcf0de617c4a27833d08260bcc5a245f191ae234444c89530be21b7c273483182324b823bfc07f009e3ef23b2c6811f79136608c807f009e05541d683af07360ec41a2870b09b214f429584d7021a0c5420481b9080217049c9824d22fe455c08e860f0eca020476482730d0234147eb844d173d1d9680182731f9d183e5a68b5516922c0c5a78b21084a044c78044d982321c2c0aa83ad08070d147318314823314fc08c846502aa1024201411982aa04645198c0682330d141918413068a05541d783ad009e01fc224853b0a5213641d884d7064606e441888eb02aa0ec41d783ad00fe14ec29484d90372041c1a2804f0892135c19188310c1e09343bf81192cbe0af4b3387648eff166c25b86d92cb9183e1a28155075e0eb4027807f089214ec29484d90762135c19181b91062041c30781190b7a16ec39b85650efe23ac186951691d7) (ReplayFast.packedGroup 6 0xeb420646c58d8a08b43654c3f8272353a61ec03d04ea027a61dc4a30fbf1f7c2624c338792086419a91a698631d1c6024c2f8cde1b4436246db8a96150c38e95308be709ac6cc45ef8bde1b6c2f94c2d854a3ec2245cc2b09163682615c48b0efd30a6329854a984f4f3c8764c1da7a24dc260dc48920c1306699c931e981f0a3434d499f8cce267a406c28d1019302e2b0872f0b2d301e25192d2980b4d0c8d84c0398fe32043c68c6a97fb13cc79a4bf78bce47fcab2868897eb4a5c8be4bf3893e46c25f7d2a723ed2fae368926c801f40f433387f7001e41722c8d4b70b2213b408145d99ca64aba27cc48f0abe1584729842d09f217625f2c5cb0aba53c22ecc47d090e29343128be50bb12f9e24a875d228652dc2ca862508fa0d445f2c02308852f8e369926c89e32934278881724fd2f86190831d033d0d6e3ae835a8913157c244847d2a9917ee2fd963e97bf0d041a4820e976b2ed434f4bdd976a0a342814bc78a7a02225dac7530eb20d5a5d9c54f0e8e15e23fec45100761ff258bc23900722c5a5d8c147050a25aa3b0c72f0ec102b624b80ac975f00fc3ae93c10d32099c8b74bab843a1aac8104b9f879e0d740ba87eb106d2e361f9826905b51ace3b78d770d6611b430a85a309fa55a25c5c4a301662e1e91292c696e7171498f928d224d2dc6440882b24b215f25b0c54f24452d7689c854896b715a408f4b598a9e4fe25aac44b21b52d4613991cd115222cc81e835520ba00049a24b4f80ca11740444b4584da3e3a59dc44f227d16ce25184512589136e26d85b30add2cd6304845f0b812cb64238b2b90c65142591c45100a6443c3e292cc964312b4152876f0d652c7e8d4819a963700ec79692bc8c5f01bc3178442915f12e44574b1780a64af43e0905c962325b457fc86726c12b662318a5e901f4e0c93784c3263208cc11d885f207a02cc1e880d7101d019e25d806691db19bc369949691c709e44e048df8ea61bb2437c0912ae5162602480a68b0716242c1485b8dea132c44a483b860e431c99847ef8e164f123b2c70b068e0c52077c0ef259503861d8840c809f038402740fb81b2132c28390c901f50dae1d5836a8c6f1cd44b9869e8c4f09849ca460f89c2579a306c75d2bc516de0a9935881ff006408f4087810e018c030945c810f0214043825101fd164e25184a11a8514a63a0911289d70a2489244d789c2253a240c17b14d111e630a92c28807153c88943ff82a23c821d7d1d9002a47a21afc25521010d6622f8ba084b312d403593010c7a111a112c2a5095e4e82103c451270508164a282018f1624f20ffc14d219907e624f84c509d616920facb7f06e62e320edc5b707d203b43c086eb0a3106e6420801508aa439c23b8677085e10c426a8e5282b7114401d80530946130c93793192706217c10c833b207a424405987ff02ab0f4406b90c0828b114498c41198b66281a074cc810f0e320a027c1ff068a04340278155068a03a44c690ba81d305540dc80e902b6046402783452176051428f83af0736237c1d883ad07360ebc20493c916a6135c6ce84d706e2076c77b811d0242033c0fa856d0c1a3f820edc27303b62f4c5c68b4517622cb41e78359067a1bd451c41db83b62e14378872906be2cec59e41db97162ebc394835f0df6238c3a74145809e0d1485d81dd279205540dc815b02320eb41d7839b07620dc40a28b1d16362c245808b1115fe2c0c378833d01be0f3c38d92ff119e2c14860966704362c5a0a2cb85164e2f0439483fe81d307fc0ad8119009e1c540aa83ad075e0e6c1d88371068a164c7e581f9040e043429a81b908020514074820103b617c41024201828a03a42c984ed040e080438a801f004a4e4c112821503ba17e43768723080609641ff8627163a2c6c58086f1262109665a48b8b166a2e3412c8b6088072c8458f8b2b1646096459643ff8f5620d48818bbf17822cf419e86f10e3507fe08381fe840b165423c91b883ff12041a2815503fe21bc0ad804f075a0ebc1cd83b107da01fc102876507b60f741ec83ff0806008408e824b0b26147c56c85bd2cde367a201c07f040e03cc043853508c214a422d86370b26100c2de824b024211f424386cf09ae183c3f7920c8ecb0d141028155075e0eb40ff807f0902013c103886f02b60e6c1d8876517fa00849bd47658496164c29a96328c4f2c14b308b028be3107c20d84730b2a13ea240c15502b60ebc58942058216136420941ff809e0d1485d41d78e7e0d5a0adc04f2792013c0ad83450c0642ea0adc15b038a05541d683af07360d140eb810d106214ec2f841d782aa0d140e281d70f9a14c41d883af17da216c02790bb021a189c103853b010e018cb3488ed0d9e1b620ebc15b038a14c4027871502aa0ebc1cd83b1068a42ec292810d03fe14ec1028bed16a229342cb84732be2075a102c34502aa0ebc1d681c502b60434418824b040a15a45f38480840b0d140aa83af075a071402790bb021a20c40ad824b07620e6c29882051076077409083db08260b349c982150eca4c4241dc1c502b62d3c41d8e97026e39aa41dc34502aa0ebc1d681c510760434418815b169e14c41d88d55185e15dc61d44818a76013c38a8155075e0e6c090856b0ada48142404b4f868a071441d8155075e0eb4292804f2176043441883b10a62)))) (q (q (ReplayFast.packedGroup 6 0x86c10c8ad7048e289a0d0c421083a06841968245078e264c5638ac1205a57cc3238abb0dc61ce455c86531496276c1bc83350436194453f90170a6e2594039870114620d1c189917706290f1e122832d200214bc1e487750a72091c3a2852307ce1ae4af9909f0f061c8c39c859b0a7a194c1e385f10796207c4ec8a9d12c21bec54a481f884a277c564896915561bee19a821b01b210e46ec43c793ae29ec541895d14fa2914542833504361bec06c84cb078e29423bac3c920022f743ba43c987da108420f864f0e0e18d429e864715d22a7c4f3896f15aa148c851833504362abc52984cb01b20f1c18d887d0a0e10e48644245865a40041e482450a5e207c41e8ae90a72191c3a2483da002121423d8523213e06ac391853d0a7220f431a86470d9120f6352883d1512275c53d8a8314fa1ad437d84cb249e2a1241ec9bb084a28644ef8969107a2aaa4ddca1513b2258454a883d85a601cc06c8c32903f14e4408c6531aaa2a223a2ca9315a610945534245883a2b1c5608a1703b62aa43298ac113b60cd410c82d30c76191c3288abb157229fc80b84390a6e4d944b288a7101209121e4c32d07922b0450b89bb0ca6276c1698ac10ca229fc80b853712ca035c0398c3287931d141968421083e2ba451089c50a5e0f2454f88111596193c38389e70a7a428c19a821905a625bc52981a906f239cc41e4811a00210943bac53915111d16196864d8a72247c29790011246109432389308be326fc21289b687231fac408432d8f1a24f2174c2e90d6a1ae456b821d144d0ba610a8ae1084210743188ad7043a086c51389ed07ce0ba20ddc3e9037659220d5c3e9206906861968391024e2b0c5758af10f1a0fb4800841d035606842e5852d1e7e112c84a41aba372146c51e8531156225c40d580d912e90e46093878d090611cc2cb8aa10aee3a5a196c127006200748d385f10eea0cb432686510cae2b2c1078a9f1476279c0f485771d0d0cb63ba8127234e17c41c89001178e423431d86530c8e3a5c3a387450aee28bc54e89d915360cb49ed85cf03d2545440f508d883a2a7c5448577211a3afa5e3c1270be2007401290b5151229fc3298bc6a16b00740128d55011214f480bd00115822a5c323842515713556800864f0ca62f765658425153d1dd609391a70be24004242847308f6107438587650fde45fc1ab8775049635545ee8ebf202e2b043298651216a29fc846c44d1989405e20e8ebf0eca4004018801d004a14f487e8cc5089626bc118901697bb1d1c2bb8131153e39943238bdc9aab11cc093917f0fde1d946aa8747211a35628dcc41b083e46d638b84fa8343049c56183ed090611cc20d801d083a165c2e585310a5a25c484a81ab014e06822f8c52f0be146ce5638a66a34f120c23985950a5e165a8bfc765273e1fba5fcc53112b50d0e1a1831495e3120c017812317f2047a575caeb0f1a1e2c578517780620074323865329f945be21c85231555450e012847b017641c435c909ea27f1c2427d51398842106c3838612a207108420d86130c9e51aa2f8c4830e1217c24fac9f51f5d21ae1ec886aa0570bc4208483b81ae20ea5fcc5b112ad1ade6cc8bf91f390c6638784fa848f108420e86b720550906123831904810ade15b81e503ce28d2863ca5d218e193457050c9a18e2b843268a88a18f19243239094958f2b143c48ac695872b0c56250b5803a009485a50bb8de6173c97c85eaa16f0cfca274aeb95da1e245754a7594ea29cc3c38a79213e299a616ce17185a3e427e3d0b71f8e0fec79950b787e60fd479546f78dee173c85b4ac38f1a2b0a85bc5eb111a31ea856c72d06ad42ae77183490f9a1b3a56dca8d151e1e1c5494a27944e284a4f6d0ab13d92b5e56b8adaa15727543c689e895af2b5c3c68a6ea12b2974546878d151d2b962428483069a57442074ae195ca2b843c68a70a003106c7494ae995d21e245724a6d82d6465252bc031003a0094017892a9417120c80049f7941627dc1c98a5694170dec1bf8a0a8fff00ec9c18235047a00ec2d984270852017425188c524c249bc42f886312f20a8c81e884f0f62504c4539095209d05560aa87ff047d12a62548a6ca13b176ca25509184d62482846c60317b94216301911a976b1214239828717690d4e0808352a107041c23292aca07f40fc4e050339312290c1c28a74840712e404b85672ca907de0fb820300651e9619087a4a033123c27992f6a00300bc08f83a702493cee01d845128a93ade5b888609b6b05e4a6342c7858e3ada61fcdb5187e04d409c8d549e6b005400c850d09be11f42204f2d927e46624e8c5fb092210c2112c273044a0a9400089d09e0311548734ef790ea22043a3955321b93b8e1a482f321ad3abe1d8834105d6552a6dace6f1a8d289e513878d144530fe7718eaf187e36d2771ce6f1ae9253619f894d128d3b1e2b484b92a3139ce06b83cb21810b9e1ec82e7082539a637e81e506064934734497586621bf41ca89749ce3036499842ed86920bb42064e6d8b164422734c2cf27b9398e2ae8594923b24740504dd9863621f42844d51a206442a5cfc113173d03068d980c09a9f01cc3804d4586624f6a640c5771cc11c0638081e92bb531ee468910a989b08740aa4c49a18a0c12623c97903d2227c862936a988b01049494c418682) (ReplayFast.packedGroup 6 0x86c50e40d3841e06848008421083e29e40698a2b021a29c4323863b05d229ac537895b066204f42128a610e12428c3298a4313aa0dfc10d8d4e827b0684086813d090611cc52e85330b1e085209ec10d034229c42978a6107924002086c1a101a628ac37e820f14f2107c20e8ae114e60ccc533810d12ae290c1bf813d14ca076c28c852513660c944ad878324ee0c1435c8ad710363134513413d8342083c53c80d314561bf45708a730666299c086895714860dfc3948199027a29d40dd86b9021e289c1e68a3906b904f60cc81a114e600bc1078a7901a628ac37e8ae10666299c086895714860dfc09e9095200226cc2988a61084a29ac3198ad7087220944bf4199834200bc1078a7901a628ac37e8a730666299c086895714860dfc09e9095200245ec53085cd083a161c1e0844b1d5904f629085cd14ca15c42968a61060a4c3c4398820821b06845398a6701a628ac19986fd041e29e42cd85ad0b6229944d980df027a290c1bf810d12b6066484a8245206e06aa122c1a114e60ccc6248876835714b45304199834229cc199813d1486066443e88d9221506660d08a7301be2b841078a790a1210e453788db0d6a0f1a09ec0df03422b841078a790842107c39c90a323ca57cc35286b5144e2b5c1e8821d0fa20c6c867887d204240dc535871314c104360d0820f14f229cc53385ad14ca16c44d980df0b36034c51583330a62228c53040d3841e068453c802f0842107c1c28a730de2299c086898903560d5c8518723148640cc1228a6501a6166c2d889b3027a1eac06f81a5106a256c43c8531206e2982069c1a1083e10841078a790356428c521802f070a29cc3788a67021a40cc1ab872315e22b848008315136629d41f481bb03321a9435c86b50336256c0578a2715ae034c19f83cd043a20bc2e682af11ce15c4166874f0cf601ea18ac41f0842083c0d08a790356428c017838514e61bc4533810d1312120c2398161027a06944ad85310b2e1732122c41f0842083c0d08a790356428c017838514e61bc4533810d131210740ed8525136604f40d2895a83570684017838514e61bc4533810d1312083c53c9001090611cc37187170e2a06ac530859714d626cc2bb8425212a14842e68a650b36037c8d7410d834229cc1078a79048a298408690950a42299418a86e30e2a06ac53589b301be14ec4ad833f128e228c467859b217e0d1c3be431594e642542908a6515c20d5c39190c70caa18f453589ed15ae173c19e885b21c904360d08245021a2982122c41b083e161c8da410d834229cc570820f14f24004210841f084a29ac31987150c962b5c1ab90a313da290c19e82451466235c40285f112b6234c1a283b9062a27ec0ee92ff25124c445098071059a1ae4193810c8be32b8432589ed048a0684539833d083601cc46d82431366077453a86d12c950e160d08a710ca20e1452e453f890611cc297859722fe092a1c2c1a12002191c535842514c214bc53342e98c8e29ac800853714c2109429f8a5c842b29c43238a6b20021be453084250ca22972017c38505d2120c2398a570a5e070c2cb85f1005e044e1078944805f10242008371038600bc297801d038a120c0de811f069a00c4012852301e20ca410a868f122a044c6208765049a1a8c49c4113805e120c08f86fb135a260c517811319011bee0178483023e1c04385857712c21bec4db470b9cc2044c47e470192f6252437dc3cf0662035c8268d448be3070c017801d08e6029c24181bd023e304c2f846f98836107c89f45b988a234721c2c1a112310ba60d08385123104f60d089b314861ca4533898920661eac0898835106e1f8c09e857714c22fe41e7820f034229e457082e925b50e1649e820f00620074012802f125617c409381a3090600bc0de81c5023e23f44a288f5070a16e448a438581ae0f7449c8729070a0f3c3d58b9f106a166c96d94e524ee1ae449a821d121917c652b81c311f116e61ee868e890b282451e8031003a27a4104847b859e2072107c20f12821e1c49e41d7890a120c1eb81d6841f1dac2f8839b041e2b042978a9f200228ec29185390a7a2abc544896f17ba0cc4327863513ce2b5411fc073087203ea107c6510c8e08fc5679001151e10941078ac4847f191c11f8ab90a7a191c29c8a83003a009420e89690c76194c564808913be01cc8b78cc2847f19443b58483003a009423d841d047e1be41078a970a6e14744b28653155216e431d89db0112036455d8073067610e410d93671a3e229c3b8882e841f17c43b5839b0a7a14bc517820f03d21bea107c52f0a462a54323820f0df7194c4ec420f92c200c400e8025083a08c4039820f0112339c21c863b15391be653f852f14f508fe2f8876b2002109453f863b0ca62a144eb839b145a08fc2918a7c847f07a4197821b2002109453f86f90e4a132c38087a910121bec181823f12ba0dc416690ea87371214241870b06ae1cfc1cd87ee8e03173c37046fb8662400421287a90fb64f7c6a28e7113fa0dc40d1902a8be31dac0d09001236614bc5388a610793191c29c8a6b084a29720d0d00107da06843b5878923662bac57485390a5e191c5478aa3084a2b3a1e3c421083a08543188ad7043a10e451385090b364f521a3cae10d4a1ae435a8a2715ae0cb610e9020834306844a0424595c2)) (q (ReplayFast.packedGroup 6 0x40a4a489431112603641214421a43e503220fc7471392131220ec01d0cde12ec04b84951836289220dc01d009613342498095057612ec1ee848c881f014c2518039101d1016373856e87bb124c025845f23763fcc39b91a286871c5c1a143d787764f621e4c16f095a04c48ca43c78e2627ca1e0c4e126d90ee67e8807b1c510ed63c4878b17a50e7622584511a050e6e7a991d11eb5039691280e4871347bc7ab4385a42e4d821becb8916320df45be4357803a4794ae189568697204c15642c387b20c7c1a0834925e60b0a1a3c63b0d9d0d1600e8a072c4a1e0219ec44f20ad04a619e81290fb10cf64a58ed2866701ac93c84b5053e11e4223432f865a3d741388f68865b09dc5a2432b985a411218cc13714d90c1e24e9451243210f2182c49d222213020a2c03b02890bae42f945085cf3e5ca798fc2848f12842518e34842b22243c942058ea60a4a100c44b08a2347a0d5c1472b19066611790a6803b24e4496864d0332248c00e870f215a081410a419989c24004173892d035614f4100819883570b9c49681ab0a46091c10084e1042a40044988745084a1e2c5464247925a007420f841d0e5a25f2100c21504020074386824683570b9c2708939125a06ac2a342e7842a24b429c85210a760b9c19b833912e10b9e00e82e705d61c3449842eb842a24e4175878b0c922b32175c939003a42b43248ad285cf0074173893d060a0bac8564305842a1e2c4a242e7927a1bfc10a8939125a007438d88d111b243144a990a9204e4f8c1b883f507120c144c882e713fd0c1649c801d060a39c42b8910912a10bc6396949885d71c444884215842a2462123d0ad1289085649682151246007420d841f0b0a0c62121d089206d0856197801d0486085449c86a5003a1cb4210841f0d6a1bb449a870d0e0a1c44498893d188e2442121c945127213844969001065e0074210841b035624f419e82eb0e1a1a3430986490c66077448f8935048e086c46788d7217e2014121844d00e6188447a86ab069607143e6890c85d71384496900112620664175890d05e22eac31e893485e30bac48684e1035624f41978931003a229c85f8809119e4f84171890911ea0bc41da90ea85d713840d5893d065e1bd4118801d05d60f64757832d12220cac47a8307215e258a0d5c1ab20010cbe27089051272192c800865503310cb60e290528657241448881e912610c9e6bd874d1ae9044e2af8112862b113492543058dea4c3a070c3dd01c10c0e198830485e71264a0442e98bf24562173c3bf1cd90b8e19f8946856f182450d42478dea28ca114c2290bad09162e29354816f0af405b423f80de4eaa10cc4b30c5d08561ee9086841f119c8fc41db889644f20ebc4b3127506ee01d931c834308f44f241978abe519209ec6672185044e3759206821b19ecb0340e388c6269a069c03d2b0501560d18054806312ac2ac402f883254ea012c139296900764a08a57004a14ec1078945003a058401289390342034c01780310822038c9de839d141623d448a86dd11f1038e01780d3127206840128031042a435c1a08ee301c6121451140e381a600bc0d08025127200c410a90d706823b8c19586f101a600bc2088371004a24e431e86490e36140c09e88cf11a21b6485f90c50d4a038c4f1832d139d038e15b8979060628da018cee3059a0bc4175893d120a243448486490de22fa40f38930803b24e40d080d3005e00c408983dd1dc62bc493d801d05e224f4482890912220e4c86f401d87ba2bc493d8ee3082208549de814b11d60072018c20f01c6251200ec031003a08244d089a5135211ec4d640e381a624e401780e321ae450c0cb88fc81c723f436a909e804b24e40d080d3005e083c800802506920bcc771863f05ce104c5768adf14520f6c1eb81d70de208744e58a590c961d1438b8a410666236c11f40258342034c01781bb0226241448f863307ba4004018802503b60d2c29287cd21ae08bc166832901c624f43788531021a08648448b2e84332ab4226892711fa25fc49141db8c6624f4378833d03b6086412290d708220d0447a871b11a243141b88d4512210916166928711e9076e37881db059a0bac4aa8a1d04364a1a0edc33d0de2435c208834106e2085450781db12a9085686b831f07ba595a0edc71b11a243146a241bb8342034c017820f200206ec576874515a62b6c4f886f103b61f345148219042a290438b853103ae25dc20982cd250d08560f48215047f14c44bb4215a16e01cc87441db95a62bb44f8834b068225dc52090b700e607a446b865f100a091cabc8a2883770684069802f0376076c069802f034210441b881bb068224f44828931128624420edc0d306820cac17882eb080a23bc4828909121a24444fb8e6883771f3486b82f1127a24144988909121a1bc40f392fe8343400452b852f034206ae32385390331068652b852f01a60d34017820f20020684572840f07ba0d5c38385390e89068652b853914ae14bc069820f200206841cd8ba70e8a2a9c520864f0c6a148c29e89f115be2adc4bb832f047d068601780d314ae0d3486b9001176a068429781ab05c6066452b80d307ba00bc383910324f62bc429f88f883572ed417c827f2272066209eca1913be281409e8a34834314bc40841999262247c2128922827b0cbc734410d8432) (q (ReplayFast.packedGroup 6 0x39ac1959135101f4d847d847d1a26a3af2326d1351f550cae89a885f10d21fd47c8903d08ca44d41eb832b2c3a385a1ebc0430932017c8c49427010a049c07981b307e23e72195c32b1c7d04261d6849d1cd60f5c262864d1a9a04242278c8c8213218c3d888611102352419e8c97193e117c248860127ea58745ce843109c2322c2e6801529720422326cc9b1b1a50146d443d7a2660f5c46293611a350f5e8998f911ea2218c3d8833d19e90eb673587d107ae112c3268d830082514443088670f46263c2148d4d0da211941fd8c690822203c13383ac901f176c407869a875b0b7c1d681e918b5203e62183b103d6316a326c4650da219bc352844b0932193402080bd101e5144430885f11021e8c81e884f0852109c2ed904722360a44408805d2c562e2c822859913324ba2408c741012a20443898de91bc204e49354811902215f42a68555091a12dc9358df4902304e46f8480f88ca02f4a2886d10cde112c42f8de700ba58ac8b484b71f752026225805d2c56010424e886110be1e8c81e884f0852109c9c692e90bd246ba326ce7f28a2217c23286d10cde112c3268001017a376cb159169096e3a22326d45110c21e8c23286a5089610a4213864d0fef02f46ed444da2d20baa05ec04301790f5e3e8844d0d4a112c36887e300821fdca28886110be218c3d1884f0f6210a421385db0bd2138c4048c9500ae0c14a1780790e42185411881e703d2493c32e87430a722dec5a983d717812026a2888630f62416464947f78082326ca018da88fc732443ed8d8c889b39ac24c87e30fee113465e47f780821b4424c866f0d4a112c3fb945110c2218c44087a30f6210a421390590bb61934650911b208e1ea414887410a9a27bc65f47f7a8a2218c3d8905919891f8e7438cb90fb700ec335d45110c219ac42f47d18fa21f8c0208d8308ca112c73f8e8d0bf21f6c6ed47e38fa2112c735945110c21e8c21484270fc6352c747844b0bf211943ed8ddc8fc7356c2258ea90c9a11943ed8dec8c9b514442f884f207a112c02e962b171641142cc864d25d11f6e45794888fa31f4401d804119bd1f463e88cbb28a2218c3d890591d1d1f463e8945110c2217c3358cb88fb3024c7e4466b88961e8c21384e309ca138421485db109e19ec24e8419095a4e04930963b252a08c411a82430c2a03cc27e847b0b36153c24183050cba14e455e866b1055120e2e684828fa3514443187b11d0e33e482c8ea28e1327ac0714293883a0a4c2fa875d0d310c4e33184630c124db438482610e4214dc87e85af13d609fc1894509963a44dc583402f8cce0174048849d08324bc435a926f16c2218442f82a9005e40f4427855123fa142421d41f7a86e163a00ec01d03ed080e00e82028f5700746054761803a1d822c1c01d0b0503ae00e80ea809f007402740ef803a03ba3d4c01d20c11e0600e91908b5700742d54775803a570a3b2c01d2a991d3e00e91648e8b00749af472f803a1cba394c01d24d11c9600e91a48e27007482d448d803a1232019c01d00651c3657787790e7d1c2e42f93708e0f2c44ab8470188c2455237ec2f7057250921cfc569073e2d6a37dc75d0deb1bd437cc2672b811bd6419886128a11bc6146933e8dcf125488646e384aa042c14186d70c06513417c8081209112269be8f4085270074368849520c2122414946dd8896028a35ec66f08961274a28944b10be176c89291688d730be414f926e8d6b323c97845f9894617e20f1c44b093a1064a28944b10c2078c00946a3971a1a3e4dc84c48d1b0c5c8d6939b09ea152a32ac44b093a54d2326d32f054243448104649a44a503231ec7a710bd18be3a5938f258d18865b887c28c2705bcb2145f9ab5623a22f8c01d0cde126483086d109760254ae1841d0912188c82385edaca630ba2ebc45f15b916c613c82771ae916b63a493c3118912962ac88c4879b156426342af8072015c24e844f118a4e045b68b8910be218c119823b079a213c3d882af094a4a522c3c5e7289515de42787b1252a01dc22f8a768adf1b5cac88623083914fe0488039093a113c20c886110be40f4427904523fa50bc94a9381054e1a9c15480df047620ac8e4853e841f024424e841910c2217c43187a3207a213c3d89045285e083c35387f68ab3024401c8057093a113c20c886110be218c81e884f0f6241148fe942f252a01e410e83d101be08ec414882f0fd2229c30e85d310564aac2aa81748a77007402b844f10be218c8b4853b0f6211f425b86bd0e5a01e411885588abf0a249184559a0fa0bda29fc8290aaa582229dc057207a213c96689b1285d0556930821d089e4e0498c833b02a903068e080c08a4b0a0cae5948b0dae095c15d92528a13037c0ba87e910f21412281ceb7281912b624e844f28964a4ca2892612702173c37f886304361ec4921833b28610a4e1499246890b00c442a44838a8619442a241d380ae12742278419118a4e04a2588610462176c0e9447ba89654049494479aa0e512a239c23b29491136368803903ba19bc24e844f28a2512c9c092612222176c0f482310c2a1c8488d86990cba0f5c29c8c5c887300ec24e844f28a24e04a25929324c2217c43186ff0b9e213c3d885ed252a50c444d80d906765352121c49d089e5144a25929324c2217c43186ff0b9e086c42787b10bda) (ReplayFast.packedGroup 6 0x4b624e84c510d21fd409681ac8be748047664553850a051c418432b893a131442f903d271a4114427805d2c52024420c844b0a760104183947725d2178410e903720a221ec2a990cf0be6488a042c4632656124c3ee804300be21b404286390655206e02192a31c7920567d795bf1c3d1b7e70795bf1eed18860b193ba81eb03d47aa460fac563eea17ecfab16aa3efa07ac6551f55030e73580c301ea0bf43078cdf19fa33d431086df102a4d8443088750a0a33ca40ac6df1cd633cc09c805d19fe025422f92012656206c67d46df828e4332310c05d2b3a3342307c44f118a48a4430888110ea18847458e830dbe58743338ed91cfe2ec47a7874d0b02183c34146df8c420174227962b012a3a349008e888c43231442f903d208a213ca17821d089e127494a88630f622184440922702ce05a402e962b00724af48c6823b034a46aa17ece6b01ea030c17e8cba8a0b09dca9142fd8832113c02b88c510c2218c43488810f621fd42828e7d007201e41188e930dbe0bf406e86b51bae117c5d8932b0c42378217ec09505fa37b4900845f1bd24cac2708bb285fb0bf474e46dfa80a3a3a310c4e10b01141602b844f118a218c3d888690fea3a2ca02803900f208c47538faf1bd6037476882fda19a1b5415d8a69024e4e2417e40f59cd603d47aa8cf91d920abe462844f00ba58ac01c8091093a217c431903d109e1ec4822938d26c650bc94a92bd043a08ec41788a710fe141436f84d12a7a187207bc8e9054a205207ac0c31d0e03d407b8cad1a2e037420d8d2881ef379c22784c701ba0b3442f884f285e18547df86d500ce0aec14286c711de0aba07accf92abe0cf475140c3893a39ac225945110c2217c3d1903d109e030c02e962b171641149c6859925d205a410e88091972506466440c39cd62084a2888610f46030c419941910b633f436a86a51cd6514443087a30896010421384e30a7617a443187b110be213c433888900ae58eca178079222203dc07a823312f21c64310487381ba34b242dd45110c21e8ca0c88559c3e20f606e8fc49067514443187b110be213c43087a3059a20cc3528cdf106f112c02b803b2c7650bc03c8aa5085120ce6ed80dd1eb520a602e92f110be49bc81e815523f920867aa945110c21e8ca0c8fbc903f436c7df4109a03a037472540c388961274061945110c2217c3d1903d109e04243f1805d2c562e2c822938d0b324ba40b4821d1972202601d963b26a2468499747e380f6376a084d45110be213c81e88610f4601ec225849d083214ec02094190bc2109c084809100ba58ac822938d0b324ba481b821d20a221ec2a990cf105617ce336861c821332c4a028e2a8187112c08486a5018607a603d844b19d23d843ff8e0a821301ec084844b0187030c02e962b28a221841e987a32832349a061c07b1c9656a471340bd817a030c0f485f28cd712dc232866f0dae098495091fd208a058414f920b0d920bdc3bd862b0cd6429c3b6c019241d19ae5ad839f02bd17ce89a92a11b3107a6a28844b093a1b5c130810b254211940f48041087a017469741e9a542360a061c0bd0be6030c0f48c8d0dae113c02b88c510be218c42787b1285e352430a803900f208c4abb8d9883d317cca2880bd01861f8c29d8c8d0082218c3d8844b0dae127402b83050aa201e429c81e703d22d4ca8e8b7a8c43229c927882f0e861db41f787908aa3218c3d880570076457421e40c39cd6030c2a8453b88965144020944481870a2436985f52266030c66084990da60a2493685f50cde02544628e83007214ec6f14551851239ac36b91330c42030c67a8499093a10642278057118a218442f8863207a213c3d892951d0600e4b1d807901ee03d41198e1701222e2cb159363034a20bc5b8887f0aa21412061c499093a1064225945110c2217c3d1903d109e030c65c80410852109c2ed85e10d3a1994650809100ba58ac9c692e91056154c82840c3a8a2218c3d8885f109e21843d1844b093a106402b803b0cd60c149a8929500f210a438e84e109fa08c40f381e10bb641b421e80c30a722804009462181ba3a722f9c0bd0be64a846c686d7226a36ec020844b021634f402e8261093a1194263843d90c2217c3d1884f08522b8c21e45f3817a36747358289093217cc369911f0bb617d431085f509320a245f186d30cde02548998f731a2e38e401c844f0a764b1a326c4b70e5e2092310c44b0cde188402e962b28a2218442f87a322d210a425b80411f0518862258cad1c1600eca2a85ff87a651422fac28900cd17ce2f991331f5517ce73583ad0be651421e9c03b08961274430885f10c61e8c42787b126a210a494a94310bd20f4a2f9ce871012379a1d6c0dd1f7d0d46311835082133e1c7b085f91c1502f61d680bd021114c61fd84c510ce21a44c787f5035e058451f829f0be6510205ece6b0a6202f489a8d98817b44d474f864d08ca1b4433780bd0086126404a9135093a106440f82912b1a446c5f58127028e17fc2fa87531042024402e88251d72466c2a78620904b12dc82f848c9043127420c8df30126155475b84c4903f44d475583f10da220762088b929037138488a45318a62204e6a68d49280a3232408cdbb1936117c2278ba08a6344cc7c891331ea244cca028cf4865714c428f91e282130eb408491351b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c694481b8cf612e403d881a875b20a424987f70cf6077424e8e6b075a2314430885f10c61e8c42787b1106653bc439889380f63a7a419c49303ba20cc46288630f62217c42788610f460b34439c0dd106e3af2419c44f093a231442f884f252a13f424984750cf612e420c807b1d563af4a688e5d0322051c2e191e525090eb624983ad0cf601ec7d548298fee39aca038897106619ec414849d08323af474f94d129de39749488eaa907b3f54a778fec906719ec7d58829912e01ea3fbc7f71009206ea718d16900b501c7494109815e042403d47f7ac1e166c0ee824319751f8e0b0876b0b5117fe24784f308be4abc101842f0bee176400c8f2c8527125433786d1052510ee1668836852715bc1494085810a352a157c55d092a1234089c49510da044a042c085055e059e7358167087624a226bd3a91c2d10ee32a844b08760174b158f570896157425b85c52532217c263443b8caa112c35284d71eae5034430885f10c61e8c42787b108760b3441b8cb90216380226bc5c508761b545de443b8cf61f8a0b3ce6b087624a435284d702ce0174225962b1f12157425b85c525320baa26bc6a502ce02543ba805d089658ac744443b89ae10ec2ff88732ab612ec3d08465103517fe8eb85f11bc510ee26b843b10e217d4419443b8876135c4388057089e475c2f888211c45135e735843b089617fc26b80410fee387cadf8cfc8fef125c04a8775051217d4950911b206232ba26bc43b0082135c2c1c07b1bd5135e368866f0896125ca2888610f4610a426b85db0d3210443e8858308ca31a22c1c0951722160c25d8ca08bff1a942b8885a8877475c21d85ff0be2381a21dc43b100a11943fb480599da17c465142438076090c9c047898bf2112c86d803b10510abe4028085107a475c73588a30f120abc401875e855f224c1578cf501623b9a451c7890cce224c45191d7115d0d3e1a794e1231122be24e84191982378c05884651cba22bca658eb89147501444d80dd23ae378a44dd1d71d3d224e8eb8e82907b201422595810caa3a32402c2e71d3517fe8eb8f7685cf021441e85ff05ce2014950957c900b475c3c480af185a4114401d03d2b311e268eb8fb085cf39ac3c4805d089658ac173853b0bb64a8414486d719d61a6c3ab880519f50b9e7358789112617e4225805d2c561274b218c4502c613841738ee50292200a449c78902cf112c02e962b0082590ca28830702ce218442f87a3207a213c2138429208a4ba42f0821d206e434430e4789a3ae3d443c492a119711e26225805d2c56224c2fc8f6319c217143c4846508221f446334893889633bc7b38f8b08ca17143c494de8bff20f473588930bfe44cc74945ff889e01742b8962b0bfd224e8eb8e83087715c421d487b81ba01ea418d5bf106120f6061883d10e121ce8eb8e3c90e3475c7d7483d8186387c41e807a906321cc03d47d187f60fd47c7478988962cb426b4581892e02542ae84b909190f4e3c48bd0818739f40618831254215c41e983d701ba32821ebd2a119fd0f4e42d80dd1bb9030e73580c307a616041eb87d10f423e423e8d1d71a010f5e9b088690fea44cc67a8e1708ca0f5a2c0d1d70fa2346a1e9c44b1cd61604061945110c21e8c26b841110e20104225945110c21e8c21384e110d21fd4433888910f63e3c1fa83d319e121ee1fd83d307f6125c67d8cf30ede535c3c98cd10e825312438cf9b07f6112c66583d388ca2e3a061c44f00ae030c41091331f21030e227857110b6514406188610f46135a061c039089e1274b1d945110c2219c42f886307a61e8c444884f0f6251549a89295067a17a49878f8f12a60fd43b788d10185216e01c8057089e1274183945110c2217c43183d30f46213c3d8945526a24a5403c85e929b11606735858110b64a8424b886d100a12e4652485b892e21b42e282e30822216c40284b9058a475c6168fc718a521b63ab963690b7171417184110082112c2e2849728a221843d1842709c2473c3ab88050972384c1fd8c6708ca3292402c55d092e02542468113822645b22c0c8050b361604418c83101ba20ce8998e16906344cc7d8480580ae113c4028831092e35e427991cf0d271a4c83a48319d3e208697e960c900b166c2c0c5710bfd135e3ae829111ca054c01a914a8877015c227849d00765144183886110be1e8c4279351085210ec37f887085c7125c3ae81531cc50af63a381e72ac509062ed84d6817b017c0c88241147d021605e80851a95090681782bd019750948538a490a26032c07841ad85624c2a061c2e30f29021673580c31d2e3a6c0d6808509261f74231932b09c2176c02e90cd20ea049c133911523863a74b2d8e98810b06b406180851bb906b674d8e6b1d2e030c0d6883104820cac2c088051f3a127413b874d098a21844408875213120162a98f908b0339ac41081ac84833d4402e959d00e2112ca2896432c56218442f8881109e4ba472a8e7f04c2154c7a78581265e21ec232880504822ce2418c05d1cd6010c24e961d29de1314b14885f207a47f48228161053e39f419588311f5a3e740a3928516b63ec41b08021005a032c5248933284920c6735882180ba567477341ad835a208432a88310caa385a418c10b1f21208641095bf1bb52086703810b1eb906b60d695a91d2506b670095bf1ea1) (ReplayFast.packedGroup 6 0x140c0d18571089a1efc749444d889a19ec2818a91101233d2226c50323ae11323e0c42310e11136281814f089a461474d444d8a0611344e38035152239f4a018cba889b140c548849d089a48e447c444d9d3608242818a91012a1dd402e8e93197639f422687c120b1140e74b80c7813610dc03080c7100a140c72b8e9b08321ad48668127012a3a748a38ddd0c7a480474c40c7818e3a4a281c805018e140c8978ee68a0720148978805018e026c21b806123be00548c081272b8e0a2424c8555093a106436b85031f5a48bc47a8e1683fb41d4230908103fa3fca47ed405195123d63178f9c900b23d4063880491eb026c21b88f500c123e66ed833d194123d606388f511f2234474948f9a26a3a4a47ac0c711ea3a7c0ff907522660a5247accbb280a39f2468c1ff283d18f631e940c905355047324613a26a3a7a226ce5722763a620e9d1331991031e04d843700c2031c74b413d8caa3d82063ce57089a234402481a3093a106404988f50076184c140945124c24e040e9944b10c2086c063813d0fb1184e20c86b508f219ec03d8ddf0c2620a475248f5889a2344b0a8cba91b31e8ca0c8e7c8fd347f4822859925d20f4410e80df02ea49543f448d18caa39f2467c6551cfd113622681dd034610e422690792c2a3322226ce97089a233c72b8e9b09320a248c081270346127420c86d7262e140e2aa80930a05233e22681a3119e234475348cf80e22362226d56b1d1e541447a8ddd034611342e48465173911362fc88cf1a52349c33784b70da2113247ac8f51bd232846f3940d10c237ac44084992b8e46246f0812728f123d674c86131cad23aeb2092e68f7f00ec02b849d118a4e04949944b10be218c11e86ff109e1ec494a87bf25a1239e04d80849013108c166880919a201742fc8cff28a2217c81e884f23fa44ec974816119f613f455948db9d26236604d843700c219ec0d18cbb11a23a3a43dc87b1bc619ec0d18ca11c26234601d9381047210e243dc1a3119e3d4467a8f91162e21ea467ccbb1d1e39f42fc855928a122be03d84231a0a32b42fc84831a51228e2ac843890f74b1c426c5591ea120f62ac8f58906f0bd43b14831994e01ec68048298b364c5a40dcf9100f6384a404cca500f633d223cc49d0986217c427929524c2218c3d8803b28624e0406c823d08f11ffe225844f1a2d07a60f48f728fef515ca0647db90ea43b48718ef685eb12dc17a4677811a33f21f1c08d1a350eb671190db1c050bf617e8f548627436c70541558076015c227926f02aa590a17cc44f1fc639343ff9004855f113c978885f207a432c3c48fce853314fc978420f841e4bc2124c03b24c24e0411c883284133a4c2fc8e9c83331b642088c6882d3083410591bf03b21fbc318865f0892131a071c4b9055d032e36a831280ff44d414c80e280cf1f445c84061810a01fc6a5849d1cd6019c030940700ce0b3473581dd1d261a94a28881b1975019e74b8e6b075a019c0b48e8f04ba584402e959d00921274a7784c52c52217c81e884f208a47f414f81610332112c7738fad1f3a15a40a38121023e0d84010802d1266032a0ccc05d2c52166430a825d1d22395c74c9291028e12dc23b928516b61b3c23283e3004200b40cc876c82d3501c0b481ad893a13120b4c6a503ba1274430885f0f4640f44278af7208a4e348fe81690cee0a8465d844f252a20247494067893a39ac3ed806700c343fc09382550502012436a82f905fe0fb4030907f1a1603cc22481ad03650186011806104920822033d40700ce077435282cd1c2e329440d94508fb7501c1d6867b0d573a4c03d8ddc8cef218c3d8885f109e21843d18cf1106e3e42241c6a51f563e543ff8cf8887719ec03d8e1a875b4d7474d42f984ba0a0436a82f885eb159c33b848c80cf0a0403342f380f63eba03fc08500fe0bcc6a594071bba3a5c74e8e9326c2217c81e9045053e219c444805d2c3a112c3c483070d5632ec12e8e8f05020bd41f687470f250bce04281090fee02140848da1010a01fc0848e6b0c0634bc1d6825d1b4610ec14186d705e510eeb0e8d94875b01740ee83ad2c3a58a4a588c95048636921d6c05d1b82327c225962b04850bce9eb828b81020764318884c825b58ac7664109a0f23a6a03fc085075a352c735810905e6501c33d843b00fe21eca7b8cf480ff120c439867b093a01ec7ea883d025a0a2c782814700fd120e804960f1a5510ee33d843b10f63a4a21dc8c510c61ec442f884f10c21e8c33d81dd1f6210ec03d42f3a80e042473587db05e641e441894f71a310bce179887b1f5d0bce227849d118a217c427929509fa218444081dd08320a3c8c28603024e20a45ac926b09c21d0499f82f30cca2d84001963b01e6120a414c2431d711f6e3ed90791062402a3edc1dd118a218442f88630f46213c3d887db059a20dc83c900a8fb71f6c41448338076113c24e9381043611ea3edc1dd0fb63af2414c07b20150426a0381090cf639ac414887b1f5520a60ee90052c1e01eca288d29059a206e430885f1036218a084d40720f20424801481b8f46213c3d888368fef56e46ac43ad810a352c3fb882909260eb440d883301ba21ce0858cfe9067127433d807b0972106441994d110e6478467a4873a9c6335a419c4b929c6346a40dc3ad1052124c3fb881b01ba)) (q (ReplayFast.packedGroup 6 0xb41048149092e059c73585890f81059e04180c30ec200b2061c083005a08240a4816702fe2a440cc918501850666016817f1522059c47393af1cd60fec232819882ff00b41048149092e1624104809b02fe07a6458808482cf00b424b82090292162401681e91522059a0f4c02d041205fc458816682ff020c65094051bb5020e107802d0412052404191850cf6026c173802d0412020c0f4822f1d4a05242b18497012a171c441927d28be05fc3a8812106ae30242de851f039508be10780af005a08242b18497012a10dc2cd84bd091a1994263805d0122127420c886110be40f442780b32a124ba20f4c02d0412052404191850cf6026c10781e915220b9a0f4c1e9041e020c01682090292461433d822f0bf2092467f422f9f623d4458b8cf4841f020c02e849d005a08240a49185013602142b184970f02131c42f903d109e02cc05a859902c20a7c30a811f0242261c4ab86c70d2223ea0f4c02d041205240418563230a026c7908084818f53ac2d64083805a125c10481490b1200b410481490ac6127402e84c310be40f40598161023e006405681210136021424b85cb0b2a0ea414a4061805a08240a490cc805b07a40418503018e00b404d843700c205048c28fbc83d3031c016809b086e0184b0a844913ba1ffa041c02d013610dc281808300c2074e0a090fe8107026c21b80610106031c21d802d2c2a020c063867b00f6108c45782af09060be2041c09b086e018428188b1018e00b404194071c71020e28180c7010656f47d54083818e020c68b82af09064012063c09b086e01840169615018e020c016809b086e018487f814101eb55fc10440c7813610dc03080c7010655fa063c083018e22c46ee805d03463a3ca798e9308f232ea041c02d13ba1124041402d813610dc0168061089e55ac07a41558ef61b2a07ac02d089603d4749413d8a9e4e3c9b840f5805a112404d843700c203d483a8493231205348fa8ff281eb00b42278cba805b03d409e8083005a026c21b8061041205048c088b11bd6195410488b11c2d04f6041802d0412026c21b8061116203d409e88651bd6082404d843700c222c40aa8209013610dc03088b12b52385a09ec0f50412026c21b80611162020c016813d11b637aa09ec13d02ab1954711413dab5223f207ac209013610dc03088b1005a376a041c09b086e01841048141219900b604d8437005a0182017c3d71da100b61048141005a460401780831f7a08240a090cd230219dc0d180f5041e12743df40f583463ddc14c900a810708240a0802d230200bc7de802f041205040169181219a19dc35281a3093a1efc35281a3093a3ddc2ac84be805f00bc04182090282433417e402f810600b409e802f01ea08240a090cd02aa4bc443088750a0a33d42a98f9c82ab08240a090cd07c500be0168083027a068c017956c827b08240a090cd034604f40d1802f067904f609e87891d1904f60178f78810708240a0802d219a39f404180f504120504866810f811a33d207ac8432831020e07a86a503461292016c10f034600b404181e9027a05541578fe282ab074c117413d827a1a940d183cd02aa3d720f4c083005a043c104814112d6099c0f483611fc644c49a94361834608bc14c833d83460f32117c02f1ecd07a6041802d0d4a07a42078f6083d31a940d183cd1e99020e016810f034607a4a028f55041205044b582670096124c04188c483d30174a7988c5280a01c433d81e908f22132016c209005a08bcade8cf0845f08bc087413d827a3f3a117ce7f03a719547c8402d841200b4ade810f19f208240a0896b04ce012c249849d0986020e3ed8860805b043c24e84c310be213c2cc8615207a47f40b0805d24de0a7c1048e7d0cf60504ad48cf5008656ec052847520960a549bf8121004200b41b08a49045e020a087c5f303a6184408791331f31043e0d18209021e44cc02e94f31f1a407419e85590f5a503481e884f0fd117ce30881d322663ef435281a3107a503404a85f28c2318440e947bf9146130a308ce9b00e2236a0e9c2090c2256f40e946118c22126474d4611815e0824add8cc510f63322278c611156a1824278843485e72a0447342099cae140c17987bf04123a3a3e0c1a311cd1aae2e581d083bf004c0ef81e126a50bce73586ab0a060bcc33d82090ec22a047498a91092e053c92f8cbb11b2218446247619bbe2a0444946ab8a0639ac0a78a9105e619ec24b849d0d564a744e18a81015600d41338cbb0ec23a642e3927d1106113462784e10e8221d43d1952126a23af2226c14f092e0254226476191d63a4a355c05d0a0639ac0a78a9105e6082424b8419197a1aac75487890cce4bc474f885d10c225ac752887504ce593c44146ab841239ac281889b0a062a441048cbd029e0bcc33d8497012a23ac4678ea5275e113693e84b70ec2220a179c44d0346140c04d80850d5637f417946ab8a06113435587bf892e068c04d889701091aae10486ab043e11340d1809b20f20212355c7bf0899087e10f8e2a889b140c1048e6b1d1e48dc74d42098f82127410484c310be40f42268e570cf639ac166875f0d55082610487c1a3ae140a179c7c10a0508262818805092e41e4104880520f20b341794209841237aa402c44d11cd1efe24e903b0ebd082674d8209051e4212226c50323ae) (q (ReplayFast.packedGroup 6 0x15e205ed3fb1f31020e61680b4805b020c016849d17e900b67a88083005a3d6c17c80bd27f63a2a05ec49d01b239ac07a80bd226a3e145279422817b02f4acf8ce881eb0aac46340d981ea415405e8cb90346127420c844f00ae130c46389af24c2218442f8863046a08f430b884f0f624c4c03b80d9011e03e43e987d503aa004c269879b02623a1a07ac0f5197244d4b0e8e0e81eb03d46ed42f984120be43d08cb885f3127417c8e6b04e60f0217cc2f920aa0d8217cc2f904e61c1c70542f984e6127415282afab621312061c74d2b4e266a056c7a1193d020e041800b1b31020e0418167280a021400590551925020e016800b1a6a0174041880320b9020e0058da2805b02b4041802d01860abc0058e230526206a157c00b093a385c5fa82931eee4c348d840c3815a3e440168083015a030c24e82af1f5612740058a871cd604dc2988f50855f2fd470340c39f223d4459d8cf4815b020c05680c308be1e849fd800b09160a5c5a6844f19e1030e22f848f09e610bc01a87a127f6002c1ab8a4f052e2d342278cfc815b020c01680ad01860be4157833c85f3117c71382f91fc10cf622f83a9067a19bc36893f509221804ad684f70862005c00d83510c9a38a425d872f15dd0cf61d4833d007a002c24e8d09089e122c490433d88be3d94701833d1ec50ea622f854f1cfe00f4753866f0da248c407b8267237a221a061c02d0106030c24e80ad17ea083a061c02d010602b424e8bf501850cf604b963f0bf6274433793f50922159c00d84f706a22092061c0bd093a030c26242f98cde1b449fa84910c0256b404b84bb067904a63b9917c818721843db809f04ce48c474540bd806e32e2056c00b093a02b417c83a9075a030c7b08e271fbe00f402380bd025251ba061c49d05f20eb40618e6a875b41541798e0287530be41d490551cd63e5424e80c3826e030c73f43a99c061dcc93342f9893a0be47b08d05007a09e41d442f99cfe499c13c87b710c2107c67840ad893a02b417c8273093a0eb473583c1a8463a1a1d6c27308be127482a817f1c1502b61b0820901590d8666f8209893a113c01b806081070214016800b010634e46c48da5150e0822041c08303310cf6397843115de006c1a84083810a002c0b394050106415469a4301ac5239aa016c02d06021e847494301805a0c041b0833d1a02113c7ae86a5081d0cf69fd92af08be176c30285f71d4e123c279842f006a006473f926704f21ef43da896d207a0eb419e8e6b232e56946698d0723321c9219ec4f3091e172c19e43ad80ba127457b913b1cd64ff466983a9889e24821b0c36101ea33d21b0c48f09e64fec22f842f006a0d5c7458b3b19910d5e24e91b0867b37e434443018016204a104d405192d059e0058d48805b08240b3802d1f5644d41808fe11ec209e41174301a26a3ef47aa849d05f300f48d842098412059c01682f91eba0bf43098fd285fb127417942f9a26a3a9c24e8e7f05e74a5c93342e7827651e2157d1351f310826016816704120a6611b8f5084130824107823784d608be01e8c06841f44d4745420988c612740f4c27302fd059e0b38199801636520b3c00b1b3a00b40b3800b1b3244d46d04167805a059c224800b093a366433d877f02ff13144308c271dee176c1e0416988ea159472987dc82cf00b40058085093a130c430888110ce222442f903d23fa213c9748d8304da037c3fc887500ba49bc15182a1020e119477b8c2721ba031c99784cb0bbe19a443b887f04da225441783010bca08dc00340c78e8e13f45d985a109c21e3c38c8546805b00b40638cbc81ef124430095ad22ce10b2063c02d018e06b443087b722fa337a063c083005b031c01b844f005a1a9424e80f701ea3f847e7923104ce248207bc4dd006e113c24e88c51242217c4318559119503d601b844f093a26bc462892110be0b3c95c40c7805a002c0638dcd0da22042063c0850346113c352800b118a15646c88d890da20d62058caef0db500b60168083016232f2061c03d28dd02c665c80ad998a00f461840838016324a016c44f093a00b401b80611cfe09e4b02406184e62482016c00b1a9a50146a4400b805a002c659809b00c200b404d814f01090186042800b005a125c8c48061153203d2030c00b005a012c0308281275a4d1c104406185e600b2005c00b010601842258f90801701842258449005a026c04180ad1522021407b80c7005a018421b809b015a2a440428e6b010602c422580af02ce049c0a48c2d018640f442f8a911cd64ebc021825d00163e94147860302d1002e1f8800b1dcd059e8c28fae818f00b4030809b015a2a4404280830896112406380f7a9ea385a063c061089602c4041802d015a2a44735809b010a4ebc7d880f71f39020e041806081630184224802d013602b4548808529ea00b403080ad15221e842258e171cd6112c24e80b1262a030e3af8ee681630174b14844b005a05242b18497016249142ca870f09da1c947d640b18b8a3eb2056c0610896113c67a808388924fc40164061805a0824058802d0412052404d8061230a07a40bf40618186020c0308831043e00b40cc93af1f1e08240a48049015a099c0b380c68333059c061808304121f0473588b1075a38b20bfc0830186377a0b3c0c3010600b41048563092e059c3d48dde82cf) (ReplayFast.packedGroup 6 0x138c280823b01f21f4c3b790c11186169c3368743079e1caa0f3c03900ae113c0d1800b093a34fca06886110be218c183963b0f46213c3d8861520c610a494a80791a82176c2808231047608cc36b865b01f210f429c87d3217e430481083c50ee21a943c18c8283c7028c01680250016078c0f3820f0ade356a107c00b005a009404281e7013a113ca2888610f46418c8a38dd483cf079c01686d7004a0be404241e7813a113c86d80250679078e0128356835b25cca4940a3813a113c0128085005a002c0518357035a079c6de41ad889e002c0d681e303cf1b5c1ac41ad80721b5c352876f17a24e049ea94e521dd028e012800b1b420274227802d004a021400580a3035a0d5c5d0845f03c7451c6e041ad80161b546ad4177a28e374a051c09d004a0214051844f093a4bc442f884f252a218443a80392702002c0bb81ad0222372a0d6c66725e2217c20c950b10c221d400581111b76359c22f817b12362c942ce94ce82ef34f4088c2bd0e0d028e0168025010a027402b8039089e4bc443187b100ee03cc24e885f109e4a5427e86670016172c2eb87ed1b6209dc2d6409d805a0094042800b011a324a012c02d059a0094ac3803f014612b404e40a3805a0094225880701461d54b13885b0139028e0128e6b013a028c61e802d004a4b3c08882672b0e05dc36b81ad08120bfc1188a550f622caa0d6c1db1f4105deac38e9a8223561c74d82492299028e3db8314813b00b4012844b014632ea012c0251cf900c61078cb8804b00b4012809d00621274088844f2b4205dc13c80d304ce445c7de4111804a00b4018803d093a04441338279035a39acacf827919f244d47de41ada22e19da0b3c1010db50446117809c821f153c07b4025813a00c424e8025089e56847d580d3897e14fc2ac4025805a027402e8031007a12747d580d3004a099c08783a119ea512473581372476465c8ca87b51dce05ac81e866b1f59043e7d883a119ea512473580db826e0e12012ccf5007a027c3da903d208a0a7c088810f1cd6465c57b87b710c212742608449026e47f40b087bb20ca0ac43de88890dae09843378ee71f5a12dc90586c90ed61dec3158025214e3e743b68287073e0bda069c2fd1f5d0276016809d093a034c22780db089e00f424e892104f23a6a06dc6d701b62704133911681b7015c3da87b9109e1ec49a489ab0c2a56ca069c03102ce00b406980db0359075625c824f04be03020d6d5850059059e016803101a6386c06dc03d093a567a069d56b1cd50276018802d093a02740d180d309ae113c26e8e3901ba4014ac88615269221449384025a28a1d2c1fa80250f2206cc06b894c81a700f424e84d7089e137480182791241027601e802d1cd6027408780d304ce1b5c1d0840926460bfa069ce6b021e113c0bb409d801627d4046809d089e00f404f87b710c2034c71e9341281a401a069c0d31f62451c70b409d9952346448980da806300c4016809d04ea09e4735800b02ce568474993fb0f4233f20b3c16729ce27d41498e1682cf059c9fd885482cf059c36b8e1701ba574ca4b8fec82cf402c06e8e3c822300f404f87b710c2203a04ec03d013e1edc43081ac806300c49fd809d006200b436b817704ce12542e583a102a2183204ec03127f6059c0164031805a02740888177007a09e424781d5006233f20eac261008e118c59c808b085e07947e58b78822300b404e8110833340f4a564177807a3bba04ec44f02ce123c01e85cb255e13cc30285f7149a3c842c7812702a202743de896d02ee09e4a8f41778e82176c046868919f9059e227810e822300f4005849d13ea248206dd1471a3500c602b85cb093a4abc30285f7149a3c84093907b0f6a15dc3dc402d82ce06640b38e7f005a059c01895c128b2079c4d78cf0806307540b3802d001605dca9f82751f1e09240188e6b0656089a018c02d02ee068c254953f00ba00fc047844b093a1064a2c9451188a078c2f085e910be133c81e884f208a47f42cc821d01b60f4408887cf0f36229c37087e7204200c40ba424988961bea0bbc1d502ce00b40bb8e6b04921d54225800b093a089c49242498896127437a875d1f1e09d4492417783aa059c016844b2b82516413385db03d605dc6ef41d5805a112c45d81670846002c10f848b2a7d059e12481d502cd09260ea82d1001600b4128844b24e609246494361971a0a7c9dc876b24150be62e58bbc85a300b429d836103d6099c1d482f928a2217c427903d10ce222424e844b00824a4c2f485e10bb609440ea808500160eb469a904523fa166497482a105a2132c30e889f114a225443e83c11b9e1d0cb3b879287831b4435e43ad889605da1b0c3a9005a07541b043a9805a112c93981d5067b002c6ac42f9805a0754042844b093a010494984e106790946016844b24e6075400585f90a7650142ed82f90752099c0f58c93010a112c0058d3502ef11948fb8b7904c609440bb94672bee274a1d4c00b03aa5014649800b005a075422592730bf20be41b0c085093a4a04433898f089611948fb8ba1169a08c4329869105be2e8c3c68ba486af002c69a433d8b96041c23291f718522e8217cc07b1a810aae225849d28a2217c81e884f208a1664150847a83ab1274016844b007e24841358e7c81eb4aaca38402d805a3a3a06cc7411102)))) (q (q (ReplayFast.packedGroup 6 0x1dc982803f06120baa03bc44b0016032c03c802500ee093c4038cff270a037203bc00b019632f403c8249019657041378cf28017002c02b8e93089e127403c934d1249015e0658cba801703247d580c91bc601e40f481db062a0c6c227849d247e39ac01b80570192002c2608863060a1ec4a4a807701e61adc204867d058d0c160f481db089e127403c923f1cd60c6c02b80c9004a002c43088630f6e1ec44e089ab04620c1415d899d0d6d0c6e0648de300f207a40ed8025089e127491f831a860b032475e41db83be03260f4830503b6112c03c80c904850c160ed830486374e1473541db889607a403c80c903b601e422581e90192032c195831b19910cae0658ca0863701e40f487551cd64e140124315918e01e20edc1db00f10c26030883085d701ec65841e9819601e40f482eb1982082474f42eb85d607a674981e9060a090e02b8079007e112c047802503ba127420c84c325265164930885f0dfe20cc2e7884f048612149894305819633e20f4c02503ba01e43aa80cb087232ea0efccc1019700940ef825500f2002c24e81e901962b64120835f187e099ca4f41e9804a077c12a827f0196118c3048cc68197077c03c80cb2b0e3a4a0efc025060a118c56c81e903be01e47518131027604dc72c8f8f1cd60c1e12e810700c61db4a1541e9860a1274012807901962b6474b846303d1077e74780cb00f21274139949e818709cc05087bb20ca1ef44b681df01850c16749849d0896032c03c803f00c23a3a175c67b00f21274225803f00f601846ef42ab820e172c031828b82a210040e542418c121c2206fc4ef085d032e74d8437004a032c352828b226a037c7498e8f00f2092401f844b093a24841378e9081bf009438082411d2e00943018079026e39ac749802504ba01e406f8ddd2a7e099c4f5954285170a0c12a80450c061b5c145820c848300943808e932c8a01e2065c24105563b441758241004a0954304846301950bae120807902160aacad18fae8557009438082aa856b04d475942ab85560ad475e86dd00f10b4609b8eca856b009488e802500f20ad436e84e685570aac08580791bda12a475e42ab804a1b4c1418255008a180cae5948b010227ac48586fc80ff182412e87f100fd09061208e9b0e020092120c3091f5e0c24155861304823ec40128603092a0974368866f156a1a643a88757149a1bb416884492cda022e04595f106090b4601286030da20af402e8079060e0cac0d1962b026a0fec2088fa3122e1dd2120c02504823f548b18e228483009403c849d086e0bac22482d11d7a1b448b18e2f07e6090440e42d181120b42175c31506360bac7f6431b862a1b4455a841d1c5e0bae18d82ea862b180cae982b086130cf41ab83151d4d018e12e804508ca041c87e92b700c6101c184835286af205419ec2ab089601e4012849d067a3e6c30184952236099c492433d80f2092419e83592b810cf603c80250c06125437c911a8657090473542ab85563a4a183c079093a3e74137891c81130974368966d156a180c022828d148e1bc44f59157248e0c343a980890dda0c16295853709bd0bae1958e6a85570bac7538079007e00940ee82ab0b060bae03c803f089600940ee849d060a0bac81e884f208a166410e847a860b0c1c19e830506ae39aa1acc26f1f4d0d5e03c80252a8a393471a813b2c890cf6012860304ba0a344f583052a8639aa183c305060e39aa195cebd020a378a18dc26f026a247218ac079007e00940ee82aa860f37740828024860b01e43aa8e9685fb3cb437642d188ca180c12e84950eba0a3452382b1010251d48ab830d0ce619c4406893f0c62137c2c785230cbd0af63ae8c0e85630a3469142ad8ef21b3a128d1550a5a44a2127c0250cde1b9a120c107092a180c12e911b0da21194b36828d045f1fbc2d7420f8fb234c20f3c74b1f49078e2e487772231077e120950282ef1554aac417584ce1c1a08ac01925dd03e63388e5a81bf551401240d39a7245d46de40ad9a7a1e8469c40a39b9e02b46e0409d89221c4a042c2ad072205d2016d17d1f210096005802d004a360a03cc00b1a95005e300849108be10c400d801727ea13dc33783510c9a56b2016c07902ee00b203cc02d01460274048859b0072015c227849d0832557c03b8079047608cc462926110c2217c81e884f208a47f494a82a90d4e035c41584d1242100b6051802d004a021400593411a5d028e051809d089e009404281a30016127406f80f901a6372a07cc09d005a03e408a40df81be028c0bbc09d005a0456166844f081d037e0518025010a00b400580df1b3e02bc21b86a5097a125436b86a50b961dbc55f8c830efa1cd42b0848c81bf028c048809d0072015c2278025010a068c005849d083205dc6e894cf25e249bc9c1886110be0aa4153823b207a213c8fe929501be0c6c3f58175022a077a0bbc0a3013a03e6048844f093a106493088c510be40f4427904523fa4a54353859d2445028e04e803900ae113c0128085034600b4005849d0146078c0f380f902ee5034430885f10c60c1cb1d87a3109e1ec4214929500f225e4280847281f303e436b844f093a4bc418285510a722ef207cc44f21b600e402b81a3001612746e88dcd281a153c430885f10c60c1cb1d87a3109e215c3d886170c324d4494a807909ca) (ReplayFast.packedGroup 6 0x168a1abc5cd1679046e08d8179a81e005a08dc017096619bc0bc83c1079e1b44b01862906ae241c1af86291e76176c8f48459230e046c32c43cf80a60f3cb0190690da20a7c1ab92cd08a21f143d894112c1a36aa1e7d60307921b441ab43c988e611aa1e0c439002e12cc64584a320d218a414f8c2f0ed650448f48459193a0144873854f06c34b3427e95e482f305e400b435fa82234fa0bcc4b30cde1b4c839862923d211640bc4167a3d201b40b343579a720d5ca088dbc86af014c25184b30cde153c8398629053e30bc05a82178ed61f1c81e888b10be168ca0684fd0892439a0ddc62911ba05e615c92bb02cf467481287212b91005e00b808f80163eca00bc439080a005c0dd81e9011e1144060930722f903060058ea0811f10e400b8405037605e421c81e9007a12ec04b800b0cde1b441ab823922fa09ac3de87bb131e22248328217089203dc7fd836102ce0b7c60886c90d960fb41fd862b0ef639ac08080c10b92061c3908c4b011e300a07bd1610a9a03da10bd17d0f76419413582390da200f425d80970cde24848a78467001a1fec2ed8fa9092256b410b8741026e04ec09885791cd6138421a80191d823ab4a148e5e86af1b443378fcd1fb2124410b878106bd05e62028439002e06ec005866f0da20d5c2248ea102f245f21abc49f007a0d5c49041d5889244b441341bb807a07a40dd81d5065711448a395931cd5075633784bb0da60aec3659591012e002c8a3862b1cd648ec09b87bb20ca085c7fd877b03aa03041e08feb06561d2ca558efe87830a1c99a4217a2c256b42a6852883d3002c66141bb807a127c8a3959f1cd5059e14f83cf05b1005e00580171aa645f43db88610872002c0b381bb08a2131a0ddc00b025208dc71b84811c8505e63dd9065021e3ea20b3c2371955027621092be802f10e40058d9b013a05e400b8d1d1fae40341e495971ff1005e21c800b1b36027401e801702ce340c712839d1dea0f040dd936882cf201c2288cd9195604c4251946e802f10e40058d9b013a05e410b8483001619bc369847908f64da409885550f7641940f48167002e38da0b3c4b726d21eec83287b5207a155409886d3089200f433784a300a646540b18a111cd60a7c36486cb0ef61ddc31586232116059a0f4cffb03d256b223ccd1f002e345210bc479042e120e7e68fd909031b4400b42178da6085c71b80171c85085e240821726d11206369847b9dfe005c78444799a3e345468183c98da6005a0bcc00b02f20f2468e95971fad0f2624f803d08f2114497a88071242218c8878e2482f3127c005803d0cde05e468e8e411fae3c1c7fc805302de465409795b71fdd05e6005803d02f2112423c847b1c4a3bd496083c888f7153c33786d31cbe4da409887b50f761e9c83280f71c6d11e666c9327195505e624f940d1242218413387b7287248c477f409d8016027475094cd100d0276005866f08f205e47e6809d1fb105e600581791f51059e2e4816682f319bc0bc4479801600f4337849f08f63f5c7e6854f0da211e223dc00b08f619bc0bc8ff888f7002c7d4854f0da6127c01e866f08f311e4490809f08921eec83280f688f3099c918447382de43c2235c451082e00e40298091281a43c4430886302e205cc3d187b126a210a495e84e3047608cc0f0921c82f34414143817888972c7c05d443d9fe2503221dc7a11b8510e68e88406883f128c0b585a4883b2f849e3440780163a52202c00b1b350f8e2518fd70fbe3bd21ebc7a11f650f3e1ab8d9a879b010c0d543c19fae591c77a43bf9ea63e7c1348f92875b128c6ed43a9827651ba0fcc16f03f10e9eaeb8f5f04de3daa1cfc4290bb6434a1c8c26b180d0d7e0988ef486af09ac7c9435182ba304c47b434b893e128c72142c38586073a1a2c86111025572068c6eb01a10cf6aec8de086370a34a3441dba0ce49aa0bec47108fa463c34c408988ca02220bcc66f0da656b4300845f067a0c6c0bc817d204a59d40ed9576867b19bcad6860109224fd422f815f0862006400d918f06a215b4577432b8da60aec0c884b70ad2482c47793ee8637180424893f508be10c400c801b06a20c263878aef0e664522182c2f5130a446a175c29127810b1e0b587e4849f458c1494249ac421eba121c18908d5087602f825d008a02dca1242098f0215a45ad812502be16341d3869a83d31d04aca857e83bf0bd441241db8c565522086c14d2301032e39681190b6a023c17891070a89023e1df904280f316ac1a24077abfe1b22030c72f080a1d8a02ec09923ba123202bc72f0ec5009613d8fa0801701dc74b8057089e127402e807900ae113c00583150262049c030808f1bba395c74e88910cce1fdc74c400b804a002cadc8e9a80c3015c227849d00ba127403c8057089e032c1048315026248fc7358e8f1bba120472b405d80c20172065c00b00f2015c01b844f093a248413392311d350326146911a80ef0094274800a80c3113c990405d898601e44e0844f004a077424e955480173a4c02e800b00ee1e2403040778016017403c9587021a0824709400b801601742b8824280bb077c03b8079015e568c02e844b01960324030c079007e112c01281dd093a5144949945910be1bfc81e884f208a47f42cc83d1043a40a4810806106950326a798cf080ef01e422580cb093a)) (q (ReplayFast.packedGroup 6 0x8e401c86d105d64e0c0998e30834f19bc36882eb0be202543ba92372ca2157c7608de5058e43c475a4179802e02540308775049104ce134817880c3002c0308e85002e069c1488499012a460c099822a834f018400581bb1ea5027639e836880c3005c0308291013a04ce24c866f012a12dc24685650609027621c800b026602746614133813a005c03082910932002c918911b0bb63ed479d8fa8813b0a4c00b40618376069c0dd800b1f66005c04e8217093219bc04a84b7091a15942a682f50f0200e403081bb0872002c36883bf130a411c41b870f26363e7c1a281330472081c7d441339dea3f34099839d0c5d0d1671b8e2508a208e40bc4217893219bc04a84b7091a0bd43698289042d027603081bb00160d847d986d1002e002c337809d0c02462cad6931b08921d042708fb5068a503204ec00b1c323ed41b182d701390d8e1e48fcc86c3002c0dd80610072005c24c8289223e176c1b08e410abe3fe4228836286c3005c00581bb00c2157c70c8fa907923ed2030c00b037610e467b80172266002c0dd8fb306c208e40058017037617d41df80611f3e12643d48565012a0bd42a6866f0da226148238741073e39ac917801500a2029c7d4812708a21ff4b0687af0f6222044319482873f08e409c857d110a263c9ab43618016005c0dd85f51f2501860308319a266005a030c00b037610e40308cf685af11447d440618cde002c00b81bb097612643d485f5077e0b5c3688f930472025403090470bb61ff47d442d7801606ec00b84990f5210e4337856d0ad622c473582d71a3a347c68781390da22614823874102790b5e0dd8017116239ac24c87a90ad615b400585f5077e153421c866f0da2261482387411d5a0c6411c83f105ae3fe422889bc85af0fc425d81390afa2214443898f0fea0b5c4f087f286333f5c7e68fd902720e74a0688ab24d50a4e04a82498932460c115c4b30cde1b4431495fa844323bc9e9836883af01acae78521088d06ee368824903ae06ec00b80950932460c259866f20d218a4110822b00ed092600b80950932460c0eb806b044312cc3148c2f088e1cdc26d42178d3a43dca5441d78da2005c259866f012a12648c185692bf906ee00b8095096619bc36984990512460ca54872f21f105b61f49092810b2d1c5a483731695005e21c800b0cde005c042816d1b16339c368829303764fec7b841bb9c12128c01b849508a2565c5d783a712410216042816d034f002c21c8cf6833305ac09a94b482f30fcc4de4085801602146cd816d802e18a42598c2f0da219bc4838745003e47a2042c017010a002c0b693fb1f5105b614986d10072125433784512b2e05e2042c017096619bc04284490da218a446e8c2f120e007c3a24085802e02140b684b30cde41a436896030c5230bc48381990e8a0b04110890104723e420ccc6d1007212543378179975e575c4e087b9108e0e7a0b6c293002d021647680852b2e41a4b01829f074227043da903d2b9a385a042c66f0da6125404b82bb03ae265200bc439002e337c00b800b010a3dec0b68e0b20d2580c14f8f732b9a11445c3416d802e0214005940f1ef5046e2518053006e0c6422892f5265a217c0cc9382810b021400b811980163d4a042c017010a503c08c854f093e12cc83496030c520a7c7038c2f042e573208cd60328223dd2042c01708a20214a06885f207a0464834829f2b9a376a08cc3c1010b50447ab40178872005c08d8085023212cc33790690da218a414f89072822349424f816d089208649bc844325760ca465680510e4202d4ae487c304be1edc8be8d0482db5044692849f2c06345c01e816d212234120b6d265100d046608d8085002e04640bc824902da41a4b01829f1f9e588cae6416d89661124369816c82f341a414f83ce8233021400b81bb0236021400b8451034e05e4713811922a10926963885f207a456cae641bba81e580c71c41a7a4ca565a042c08502f2046c00b8439034e06ec25184b30492153c8348629053e30bc3b591e908b201441b090e68493128c834829f049245f43da903d023202d2124d4111a0d06ee2598ca70c5245f461787b50ed6215c22c941121ce32bc27e849f24c5069e21c801702f2021408d81a72c0633d20d3c4b30da6201c224816d837641a2042c11b02f2005c2598085093e153c83496030c520a7c617876b034e05b41248a11207a217c97a8f9084930924711416d893e00f48be826b0f6a05b44904249807a11441248920834f580cacb8e9282db112442b835f21cd021608d8179002e02148349603053e069c228816d079f5734591903e834f069cae687c30f6e00b2124c26b1c2505b6a08816d049238a20d3d4111c7505b6714960d023301448f44085802e12cc369817902361a9408c81a320d2580c31482b9010a112446e92bb233a40940b64085859a201c70b803d0946014c98c92c710c2217c43187b7207a1ec4a1c80b3016a4af406b83d10466021208cc017096619bc36981790236069c22490690c52237487382b9185e4aec00f919d02324094786865d0cc21a541a682fe834f201cb018e171e3e069c96343c18a9e127c03584b30c524de4617844708921dac27e92748237005c21c811b193600e40bc8d3d00a641a43689603053e36ec96684510f861f143d187b10852586495e435f89fa) (q (ReplayFast.packedGroup 6 0x19bc25b886b156a180c064828d0de20efc1e7847501c2104c10582110426145c06681830b76071407843038976448217ec47d2bf5093e2f8824e82d3159c0b4411588b20452178c4b90951032630180c883c7159c0f1424184ba0902176c451163508be24d8e6e83af12d40eb41fb893a0d2a0edc49510d903861a080e083771c0c18140f98bfa03e20d0c4ab0d65063622c8be6801f024400741798de606820b6c45917c904be33d8c2a822b4ce45b940fb88b255ba067c45509f1028619880fa8113009c04580170da2180c04480a126ba002c235874108f601e41a5957b1b350286337828d0ea6449483e84388113022c01380170c064d74368800b08d619bc378933f0d3211c421c886b113a0bb433184490111022e01380172916242cae54027804e01deadc8016804f005c01380770c061b4412e94dd002e2ad430186d104ba19bc24a86990eae1d443768a4d08ca022a044c34b1f5211ec4928d9a80f33fe46dc8feb1ff612040ed80a080ef005c30186d1004e0974a6e80170c061b44013808926ba01dc0af8c3f163101de232825d020e08ba013c017156a180c368866f022a01dc24a87750d32009c17e4077819e0454005846b002e4d7426584b7025e05e43bb86d102da0d5c883866f0ef6084c126847b00ee19145ab86970056144c03c854082f31b44617864306c504be08a84b7019e005c368866f025e1dec3bb816d06ae00ac3b1951b0d2e01e45de416d801611ac17888ef0fde05e4756412f8da20d8c08a84b70da2482c33786c5019e005c265860303760bbc09786990e0a24dc41b412f896e11d45fd852307810456067801726ba002c23586030da2045409784952236099c1b1816d03f60d8c4ab84e282db005c301866f0da2125434c865b00561afc8a9412f825e002c235801726ba033c08d81150da20d8c4ab872d21b24b62097c1150da20d5a08ac0cf002e4d74265800b08d62ad430186d10cde05b41338115049a190c0fd807708e21a64382818d0ea21bb41928bbd0a46162c92d84dd025e563a271d2d909bb36cc7188feb073300fc603432587be0e620c6c0170c0619bc368800b08d64d7426580cf02da0454126864300ee11c434c81fb0cae0bc408d86c70d9a0c145c14115802e002c235935d019e1b4438e818d064a005c55a871d0ea21bb449f8a4d0c061b440159153022a162c5de41159df6148c08a84de86f7148c5de43258ec61ccc110811a860b53247d442218fde4b62104cc1302ba2c620c6c017001611ac9ae84cb019e180c368866f0d32125408d866f0da2180c34c84710e4206341bf411b9b66046c718418d86f60c14192822082db005c9ae86d108d6002c23d8b56819f1b4400b828d156a180c89283cf0cde491c158935d019e142c1e0816d09ba093410980cd09c606340ab824b163106360c6820889c717240808183039d137633786d10c060a3492382b10de24d7410591570cc60ef41d29199024614b429a81d1049630320b6c66f0da2005c301828d224a132c0b6824d0c8601da0b6c66f0da2005c301828d224a491c55a800b08d60f3c067850b07820ac4378935d0996082c8ab83bd074a466409185370a6614bc0dd865d03a21b04125839f161a0e747e640cf8da2005c1468ab50c06002c23583cf0cde0ac4378935d099605b41b19093019e135e2e68bbc819f3ecc26b80cf2855135e26b8b1909b7354c0988e5e89af1d0409384d39f520ed421a8c9908a2120a21ac40322261554784416d8da2005c3788603051a44940fa864302d907d6368866f0bd905b636880170c060a3489292470cde0ac4378935d0416455c1de83a5024605b40e685cd086905b60b681f4839b071c29e81cc89a33fe468e95971b85132e00b86d1246513062dc8ff8822b1fbc08a44bf8dca1ba43b144a5904e1b0425244ad9f4615ec7f743e7a1260fa41f38a3e87bf255c1ef86c68953061c85c44a58b924462245cd21238d121628780f08907371469d863d1ac904be6cd812f1cbd047608a811c890336e409d8ff888f73e7c7c9826f1b35047608e8c1282373fbc7d18feb0236343a115c22b174911e632782fe81df03bc28c446b88d6504436884b30cde18a42f6446b8da219bc00b8603291612cc314940f00ee09348c342fd8eae1d4417e443990d606ea21ac24b16251086032845b21650f4e1e98e3b1e72058c78143d3858e37ec0b28df281d303a463f43cf8d361d6446f43c182661dec2e143bf86920c6a1dac03b007e32321cfcb4116ae0b3c5b64393979a2f443c38bce870346748fd832886ff2e4c5c48379179d0dee47781ba86ef2e4c1e98bce86eb0dd41bb838d07022e021bbcb4906ee2d2a1bacb0916060dd4585436397260d865e6878b17a10d5e5e78bcd0f1a2e4a1a8c09906a10886110873906ca1b1419441f58d8a0bbc365408583ea02121a2cc6118b20dfc63743199f1e3e8c16f849f0d1d0c1647793d306cd0b5e58582d316010b565cc83b5172e2e52149c4470a42110a124cc37187230d2115cba30f0e2e9a10bc5cd06ae2e4416a8b5283eb07d41bd92ec83eb2dd41c38b8083771b1416086ca82f32ddc0fa837907162dd2099c3e907ca1b2a030cb7b16a60e4c1bd8bc107322e1200bc00b02f23d4c21c8179001633dc005817900c2005c18c82d70265069e4c3929a826717c40d3866f1d42) (ReplayFast.packedGroup 6 0x301a090cf691c0e339401b8121098904763b7811c824712543ae8151050e52a447d4121a8de301c4338397071a085208ec11d17a1046e62882ff023631c2033c08d00cd0476a7293d52149046e1c3963118bd03e69558bd481c34b9c4478cd480cf009c00b806701f2038408d811d191a367c6ce83c91a6904762509597098a21843db9547259d046e08d95971a2634ac6948275291d038620b80e1094204746998c911b1e3634048803b08a203d494995332895047601f959719c60ea467440f980ce009c14380f9023a048464980410942002c00b845125e2512c43185db0d3625cc0918d3f1b8a443c22c8c4282471144978886300161dbc63b8c51221e116469d4121ab2e32ea08ecd832b2e337a07cc027002e038407c811b9a86327c6e783c91ba503e600b959719fd03866c9959719dd019e0058027002e4dbc07080f9098a2184433885f1102222481e885700ce046c6d88dbb192e34e46de874b0a9e014c3b793eb2aba1e3c3c992cd0b4605cc0b8897f06720a9c8cf411b898a21843db803d0742027a07cd0091fda401468d8dc11ef21d2c09d8039080503866cc8017004e4dbc7a88287007a51bc09383c300f33ec4a2d8fac80cf3da47ba8f7305ce3622013d0792c2a009a015c25d08ca331a013c2f9004e019c146869704ce180c01580172b7225cc03c8bbd06c20d8c0e181bd12164d3c58c811d04620df418c407986a2243c162897303ba068c38287ef0ec613ec39987310e5e12f4070834d08b210341ed80790242070c0df8b2715f22ea441d8b7a80f30b140ae8c13160a2c545878079161903861048db507d6084c04e80e080cf56e40334079884a30b2033c603224a491c00b802712e61d040338363177a242c9a781c3037a082c090825b049a01e4066840118262c62066c4590701019e3019125248e00ac013870500ce242c10582110cae190c22180f9019a002c182847b169903369a787410ea61bb4091807980163ecc04484d280cf009c3828603224a019c3f787630416084439986570c86110c042800b0235019e30180270e421c1489292470056005c16287410ea6019c12686570c862e8407c86ed019a03c4091800b00f1048e0a194f881e3143421f40cd875607341f0836f0651019e382839f0416455c4f580cd077a048c5de8b190a72019c264839d174103861108f8e8057009c00b95cb0056242c14186030eba095ca8d82f72a26511a015d5b90055033639983a50ec500ae01395cb1216009c14182572a36180c00b82f72a2600aca2340cba226119ca37402b84ae0a0c3018ceb248e005c37180270e821d4cac594170056196cb368229089211641068035001613440448435090500ae12b82f713d6455ca8d802b04ae1d0400580cb08921164299852709a2136c241848b006a10d2065c7410cba08b416583e5019601e426884db1801032e03384410a56072a064cd5b28de022e76581311ccd009e00b8603004e125434c87350ce219cc2438377127e022a013d5b9267e005ca45828f04ce1bc401380c9019a1f5c162800b098a2f3c0708b6c8193005ca45860329ca0b145e28bcf16da2f446168787179a2ef42978bad08b210945d04027a67e0a3c13386f12916005c065860301921a64301802706ae2ef4243852f0a46019c38e802124ad032e06687d701960fcc162800b098a315463780e190c230b43a587b7259e370a066c00b1f3d032e7c7800b1fae3f346d3948f1fb1032623b933f002e522c162828f0c06009c378823f05d20b14064878508b2032c1ab864306f610fa065c09d06fe3e3a064c35708b21c841c080c90a5e2ef2064c3570e3a116423a80c90dda1434ab340c988ee11d439f8365041102765a08b9305a62db2045c58f0386165a03bc09d06ce026424640678a4614e4220402788e257e200bc017004e149404580671cd61f44208824f26ba057c61f8b0a80cf01dc3378067004e025c3688017156a033434b81df0e0a12ec127808b0406441c3d480c9030e149405b86030b92040406585452416144c161832880ef009c033866f0da2032400b86030d3211d40c380b709762ad42e481e300ee1b0c376871f0652084c18592f3094903360138067002e022c33786d10192093c301933f248e061c25d85c903c61b0c86c82130415022e33786d1004e019c0648017016e064c04540c989760afc0aa408b8c060ca4109831a80ef142c178406780ee1b4433780270976019c43580170a4a104420683410c060d2497980bb037a2ef203bc0170c06019c01385250da219bc25d886b156a02dc14686f1077e0f3c1d884130652260410880cd02021212033c067004e1b4425d801700ee0f9c90582bf043901de033802700ee0f9c36883628113136c75f40798982136c75a8201076a153c8898d5280ef019c01384bb03ea005c235800b012e1b4412795b90a4a4d74382864100f211ec3b180770e5e1a5c621407980ce009c25d81f50c8611ac00586d10cde093c00b8525016e2ad430180c9051a0f3c18d847522ae27ac03c8329026640ba03cc50f09be14dc75080f10302085a033c017004e1b44378824f0a4a0d5c39083031cd617340334077898253247f5874b00f1009e03b86d1002e180c3378089092a443415e802705f21042044c6d10cde022425b8027002e022c21c80e1082217245de40e18da2))))) (q (q (q (ReplayFast.packedGroup 6 0x69e13392ce831b00fc24f8017034e03747358385098a063409a81ad1d59070e26281ad896a01ac3b7849f0389069e01f849f034d048e0cc8185093e005c0918fd50ede002c2628fcd10be01ac25a81c28247127c013801702163af43b780dd1cd61314430885f0f6e215c09181cd00d612d40b981ad26ed07367f58d15026a41ea091c0dd092a005c14386370246320a0e2c85f038705cc9bb8857035b0a7c30a89952562111a0ccc185092a127c0138017035a1dbc0cc84c510c21edc9678267038318dc5e8405b893e131442f8857207a002c3b7962902d64e3402d8c252592169c2d48be1278e0aa42ab850718e221fc1fc882e831b0a1c01f84c528de218409387a3031906660138185035a1dbc00b81991c463cac5de81b782d64f9a0ccc49f004e06dc78f84c510d21fd46f181991d5506de3b78495093e009c00b875d050e525c5eb86370cca320c78f800b098a219c45e86ad0c2a378cb14805105263ea20d6c0171d7a3aa401f849f002e069e79484c528de218409387b70f464b3c13382b5031b526c9e5835a830f0b44a37418589ae009e0138e98823b172c8fb810704c64a9c08e81ce8307529c143949c82e712d403584ab0ede219c42f9377117a215c30a8d77088e11b41af402782e600bc013801703061e0c39a897327aa04840c2899503d22654255803b08a2002ca2585db208e1a6c133967f1b35060ea2d802e82e7009c00b81730f064f540c289950303002c7d44173805e009c3b78c8300164d84091c1231f51055622d939882474ddc30a81d682431e0c9ea81850171047626c840c80f31d743788f5a80cf2fbc4664041802e3e6a017c0171d3900b661e906b1719009e0208e1d00f2005c0178027005a010403382a501070b145b64079805e01047cb4067a0123f9c7c58e510946002c262901510c659643d88d2b08a24afa020c02d004e127c03380791522571c02080831c2a0fcc2628867131e380413482df04723292041d5c71522053c24f82a501061314433885f131e40f48f9917902c204741f986a305b6333c13381a6823b2a446794083a62a432a03cc067005a009c02080792b8e1dbc24f84c510ce222470a93b91c3501e63b7849f09320a9400595c700f21314430886710be22043d1898f117a222481e885716421ac48f990cb20ba45e42e9846d02e605c4000805b0b46020c351861f114a229c43e81551a22219477e40838932020c9dc8edf2b7633a2041cce310ca3b6a03cc2a50ede127c03c86a3054a30749b88ef910be56ec81e90cb1a1901e67b98f6926e220049dc4041805e384c0178027005a019c7a6849f002e01e4262885f10ae33540208cf110ca3b92020c49f098a21843d188630082105c048845100a643c49a8944b270605cc0b8823b046607843ce84cf243501e624f849926e2217c81e885719aa3bccadd8d0100a6020a033c02d004e00bc00b80791c42005c5488f5b00ce3ec208dd24106b501e60168027005e005c03c80171bd901e6754849f00163a347d884c510ce263cae3807907e609a416f82391f72596467f40799fee3fd41e496591a25019e0338cca805b00b46cf802f004e00b400b8fc31f2e12845fa8f56805b00b4013802f002e127c08d811d0246048403c413f990653946354121893e2fd42b881a3054a002c35184c510ce217c45e903d10ae2c846bb90cb20ba45e42e98c9300b6187c44f87e1027e06040908db2830305441628bf08247005c0178027005a046c24a81231a6e1dbc24f84c510be215c66a8d610b96320c4b994428247047400b802f004e00b408d876f1c2600f424a8123180d046e24f8f5b02363aa411b8da282bf05442e5818c805b009c0178017005a050c2508f5702be38a45fa8d3e82bf3e5c11b8d9e82873f9c7c58dd3046e3942016c49f005e04740168e1300f32fd469a402d823a00b4020802f004e01e43b7849f02860a941c8800b098a2184433885f11021e8c4c788bd207a215c5908d7723e641742e9846d02e605c402d85a30c3e2294453887d1b3a0556005897f2aba10ac3a085db105e1a6c13393b2828704740168041005e009c03c876f002e3654099c49f28de301c09382672bae0f0c5e8411d804e38040178027005a01e43b7849f0346005c08e84c510ce217c45e88571cfe0a940058e850243116c0d0411d977a2f443c1878529ca25cc9ea909f078a09945c9837f16da2ca45a0809d066a0ff41538171082901e600b80791d19046e7168bf51a8501e600b8ded1b4601041c88ea880cf114402988211d5100b600b802726de131443087b71ea200bc0168d98805f019c24c8017051218dc8c0810d004e046c03c8e990932005c14486372302050408682cd004e068c017876f190631440e081c3036e2f6c17f8c71184a4df419b83cb18be07ac1c38c8507fa193c41f8d51190d00be6f6867b005e43c40b78e6682373d3c7448e8d0ede320c62881c318e2046c1c78c8880cf047403381211b32367c00b8d5b011a1dbc0208133281a21843d18427085213842ed85cb035a320a099c4511919048608e80271b050476033811d2b2e04840468cfa8243565c01f801702421dbc0998c072a4904ce24a812384ce18dc73a4121ab2e023400b8cca823b3eb400b80670246009c090811d1d7904869b78ebd0ede04840998e2f252e30f2099c03d0742) (ReplayFast.packedGroup 6 0x70e7038e3b007a2fca0a1c143042e041c23281c300ca474487e95bf03be34cc0c68d4283bf47bc04881df04ea0a4c136826885273d0c6c78d9305230a94147c0dd098909a67a184c510c221d43d18bf683bf3d0c20b826904da363c0ef8d9284eb36340c68dce84d31c1c61385e71b25070e2028143807e2fccadf810708ca09a403291ef23a243f40e1814284d300fc5f98273259e1ee442387bd12da002c13295bf042e09a47208e4317ee3824155818900c509a60838273259e1ed481e800b04ca085c251826921fa0144059816105563eca134c273259e1ee442387bd12da002c13282171f662fdc7a9424796220bea10bc1070016091c10b8045042a3ad2123c107048e09c484d8d87008a002c10a8db2848f091c083840500ca43f410b4247ab7e002c96787b710c20e641348e3123a2091c2624269807e1d246024265807e30c2131ca4923ed096e3a38bce84a347bc7c9405980b24042127c00b1b910936251934a847f470c2bd82672c7908b60058f5e800704dc24f942328de04f433f8002844b002c6d341d7a1e6019422b81d684471144627422188921854ae7421da3a23ea2103c03b040d086e0058d3a842f0a746c38b56842b09745a74211892e4b5a106c803219503960729360841347c47d442038966549a077c54b0a92135407741f583ea003a100c00b1f6d00261f881b08007000c00480f483eb23842cf91f283af075cb16851f03d250ca0f5c00b087507a6238844083bf199c07a41d7a7e611c402384572bbe10ca061c13b0185073e0b194d2838b116431481c52b91073622e9616838b196411885db05d9070e0e181bd1c19070ea5d8e3b037a40220e0c4ef0c5220640dc82fc837b089411882a504e62d442ed865d0c2a4b0c45b88bf0f6e1f2c47841b7808a09742104197a3a205520c6c26d0bce470a09fc2a52585043e0058fb4811711549cc405984e6199c15284af16a2089482e88e111d247cc9d986af04364d9c02c83d5224500d609f801712e6516c005805b027e2ef40c68035093e005c045858522524fdc0cb408b8016016c09f8bbd031a043c300801712e61d0401a849f04a2065c9fa845f225614bc32c808b0032189418481bd06c506a606793f7096a48aa0cbcf811b922fd47ee418d8d26012c111852d1fe5043e9fd85cc806b00d43b7801700b6043c5e8413f80b604d6ad680c9999a4fd201ac05b27f6032402d80170069043e39a89732b5900d6133912f27ea117c6668d5b0c0212442188035013e1eec832810f1d95032688b805a8117022c064813d1b9d032624f808b019204f401e8f868117022c6ad405b80b63a6208dc05b0236005c7e1813f1f463eb46cf8135032d04fe00b805b1f8606343ae81a926c221843db87a3027e367a0d4c05b1d71069601d94608333058c41c9360832f00fc1c2418d80b6367c02d811b002e3f0c75c803f070a04dc7dd418582921254055416589fa1854222407988b24c0202dc027002e016c166807902360fec005802f0ede06342e68185032e1044638878527aa427c4ca8c1f2986059477441858b9a0b3400b85b7082231c43c2909f183e530c4af41538e6a1df439b848c8237009c73540dd90ce217c45e8857034101e602d82cd004e037473583fb0016046c0a9937110c2219c3db87a3111201e40d695290e82366c09fc495007e4b3c9478267024e1a6ca5493cc80f34dc443087b7059a0fec08d800b093e005c03c8dc9027e075c00b9372827f04fc0cc8c6b0ed61d7423780e91ada0d340b2841307b6308a03ccbf5259e01e41ac4153804e016c16680dd002e39ac1fd811b1d7a002c091d371035a3ea208dc017177a2e4c3d2841129ca58bc3ae839317a22ca429185a1176d037601380170b9a39ac9b8818d10c21dbc3db8fb11b464a947df405b804e005c0918185092a016c06e8f1d00821dbc0cb8f8f08221f4463887830f0a1cd44b98637063a1a6484781c281bb005c6d78d730ede063406e849f001613140d68da681bb35cc0db8d3680b7046c0c28495004e005c02d810b02a60a242db91df015600540a481a50352070406e8cc283830a2424a80ab10e606a679d8bbd0bb6162c34d41a5896a2334225930901da408c17f86452601016e0c28495004e005c0a992a1051218dc0e0876f1cd6065c02d83f5035231c40b2816b13162f6c0d28c170292375a02dc05b1bc10706950849f1cf6131442f903d1bda502c6654153830a12540918027002e356c3b781531ae20704141945b0f061e1439a94e512e60c7434c83111b2e070e1fa8344838312543b780170381054e24a8017050e070208dc1850246009c00b8ebd0ede046c6d28f2b177a065c20887d118e21e1484f8c1f29860594779411b802e009c09181851d7a1dbc24a8153177a03740e18289023618dc62891df015600540a4858b0d3e2f5c644866506da22e4632855b07063be20e1c49f038636e20a9c017004e048c0c28ebd0ede12546cc82890c6e39ac08d8eab07ea06a40b093e907a5046e14482eb02a6046a0d4cc25083a31c20cbc095092a0bac3ae8153052211fc0cb87650d35066620887d118d50636641813f0f061e14a72877d12e60fd41f783e918c61c8c6018c2302ca06a41ae800b17b220d4295853710f231f44bf8c788247127c0138017030a0664091818d1d52002c26281ad1d41)) (q (ReplayFast.packedGroup 6 0x21c0db80fc805300a402f937b005900a6016804500520974210814c8057127c1264029805200b4022808704ba108412e800b008a2a4405c802b04ce09cc23d8fb702a21d7452386030d160c3491682b0805700fca97809f08921ed481e92cd00a242ca014c02900165542014c02d010e009c01591d1005100ae00b803f152200ac603406784de287a014c151156a097402281070b961194014806321fa0c8c416828b0046164417783e901de11c423b8346805b021c08e802d15223662016c0a900ce047470b811d0152021c8e88c2d0946050c22e8fb11ea20a3c0168fad28be3e7208ec0a9010e04740aa811d23a211745488593034234d20aac0a9010e050c0aa8e01073209bc0af8f4e82ab45f43db886102aa08dc9b08e208287050c0aad1d10151047603d801702a902a60c080a9010e03f654884048153021c07e80a9023903f604380fd0016071ca2f8f5303f62fd20e3c14300163d4c07e803f0016005c9df809f0f72211c3de896d1f6e2fdc04340fd810e2a44005847b01fa00fc04f87bd12da002c00b8f531f3e3edc0e1c5e72ac103f60058de5010e03f406ec00b1d8902a62e58107004e05440e481d1080247dc232826301da2112043c0dd1ad20374b2c818101ba010c0438017093202a4133814d0946002c05c90832c2647da043c087011d065e3a48e32810f5854043414d80163862043c00b010e3b0c9398e84810f009c06e80430892050c0cb814d231211c423b808708020c8c08391f7038e18fc17791c4832f122400586a50ed2065c3a381e6832f2dfc08391f715fa18fc329864b06622f2c5e98bc90b9e1bcc38d95110c35037606e80670302352c06e819701ba01ec00b917500be1f5caa18133801604165fa8e84801f128c9b8854f001e217a06ec0dd1b3203746f180dd0302019408390fd0531037606e800b020a370c69e84a323de116c6e581330522373a099c00b23a2370a082c00b01ba04140e18e4d1c821284032810721fa04ca0e1c00b01ba070c022825d08423eca0e1c0dd044e0e6202cd00f268a1ed481e87bd117a263c02c900e820b002c06e91d11f65037606e8105002e070c69a859308ba06868f784c510ce217c45e88571b460a940d08d9e838703742024105804e1b6406e91d10809037620381b7080e1174082801701ba52040decbf51bb5037625191ef046e131474680dd1d1104160138105037a002c1328e44837b06f4022825d0842002c1328ec2837b009c08280a2837709b461341438db2009a099cbf51c1504be1528da28253364c1528d32820b474436c402b91823db46d04027804e44d40154027880e00ac8f7802681fb002c5488d53054a128c00583a7055d02e61528fb88147002c11b8e84805700ac74d40898016371c72282371efd00ae05c80a303fa02e43d080b90056028c0608107008e0852015c0b9020e028c023800b00561d1c10a8fb2805702e42308107014603f4015800b08c2041c02390fd04ba182410a802329fa0c1c0448c1481fb1da44608a0280570974304802b077616ba051c0b911a202e43d080b901fa115c46480a3008e47bc210803d1b5204846d58747098a2184440955d09c2253c9f984710c724e1a01ece7f04f200f49338c070f6e51c471440fd814608b40518225017241540518279007a002c6038e2481a7002c6c540ad808e002c6e1870701fa265c6e440a38172415423087a101a6028c6998d8d094604bc0bf40a381a602e42309055020e108c038826d020a45cc8f78231024205fc05684c510ce263c16c82a523a2028a090c4a3093e34fa082c0d30172118482a81eb01fb002c0bf84a31a75034e05c87a108c241540698e8704e60eb40bf40d38f4200f46188bf301a603e68f78fba81a7002c1eb40b981a63a9c0698f9101a602e454880f9131a1da44c6947d1f1d03e606980b92cb2233c7c940d381a602e4b2c820081a702e454880d3131a596407c40d38172034cb2c8180810730b404140f980161da412d8bcf0e923fba069d5bf2cb2034c70c86551c01034eb2c800b01a6099c138826d276a3daa069d1f70462420c028810715f6002c25196591522068c0388b57098a2ef4433885f0b92263c81e82df01660fb41f983f702c2035c07e81c70faa049c0a694e9218a12b40dd8b7c817302e40698fd3043e03e400581b71fb503e67b2800b1fb636b401f91ef1fca47447f4876f0265034e05c80d3020e011410a80c081a702e40698da51eba00f4af58c071c4645d41dc8a871faa04843b7829718a1034e05c80d31b0a179c0058da723a236bc09791c281a756fc05c800b01a6389470191d1297638b2069c03f242a301a05cc0b901a6011408382150401034e05c80d31b7e3ddc0058ffd23de04a480340d3817256fc00580d31a82371c25191ef08b637448e882911ba9034e05c95bf08ca08048f791d101a61b7c0948e4e81a747bc2518bf5098a3e2406e8f8c8173050c08281bd1a72034c8ba849f00ce2a1c8fb8db91b82048495384190cce1dbc57380b919060a7c2e580f91b7506f6251800b1b7247bc22d8dbd098a47446e080dd854a0372082c00b0286041c0de81c3008a085408241c383be47bc0cb81c283bf002c71b8f7122ea00f45f98ffa837b041c0de8045042a06020dec465037a06048e882371ef1041671b9175020a3fec090945b1ffd) (q (ReplayFast.packedGroup 6 0x1dbc7a34075818e099c13c8fbb098a217c81e8fbf0cce014c01b845301660584262946f10ce218c45e87b100ea3d548db860904ae0adc28d89eb03d101d6093840908a6072c07980751eaa08c43b791b70c120adc356851f13d611c48b840c7806e301a012cd9d006e00947198e4d0e9209ec4cf40259b3a00dc0128c06817305442e580d8813300ac04c943b1f7a123c06384f323b2114c80c8019002a3cd406880b881b3164477d95e081a3158c0a5942d023e48d41f0819f01da040c2ea8444818f50ec7de815109e64764229901917fa172c0634099805602647de848f1b420adc5319297138103265ab80850c8e06fc2a54099a7f6032401b802b013208bca3740998132057460986d716310266248809908a6455436b912b27ee180400c84f7062e04d40738763097e19cc3978733061205f40da92d881934fec6ce40b9898a217c81e80b8818f3bec00a95e10eb502e67328ecd25ce37aa05ac2c727d5018e0d6936080bb054c074403d8c924b9a001c0031d1d00ce251854f00661c2a01cc4fd006740f442b80b5003b168c14f94fe802340f40084003800632ea008c16b00c61aa496440039d26000c203803900663a4c0018039080e004401e8055003a114c98084fd2b9e5004068816126c2217c73b8857018500f600e8571007a092ca1d948d1ab100f602e801d08a64c0428684fd280212d404b84a1007a23340b08e79026e48f406387b51d9a215c077405d88a64c0428684b5012e12846ac803d89220a1c02e842d09c2333426291610d4221842a680d8803b114cae7861524f20a7c07d80c92c3e12846ac8037014e51ba008c4a10ae200f4333805508a6573c0688161003a30fc9b0886110be1edc008401da80201ac04b8571294e587ca5180b908160d9c506801d1f45034630a8995053e032696188bd15fd00460b0857120f600441938ed3027a35f200ec15d003902e69b8886710be22f442b833309fa030a01ec4a10ae200f42299401260213f461f88cd02c202e426280c790c2217c3db885720f6030c6e840b988a6573c25a8097092218949fb80c90dae2bbc39795ac80bb1244305805c815b11549fb86012b6901de1b4873b00ed00f603580970ae24ceca53961f294649e42058367053e304c0ae801d1f4605cc9b0401d96162c24190837506e60de45838509163a0c2c00e828301a21d9a01cc039007a05d483a403da25e3a6a01cc039007a352a044c45301bd00f601b84a107523a4201cc4070072022469a8d7100a61284262885f207a02cc0b096292b361a946af803d1b3d00e60568407017234d4051866706e210dc25080530e0e4d8401c827d10c2219c42f880b10ea22f481e88a1273a02d41539365264900e601c805308aa12849b0886110ce217c431888110ea222481e88570f620444059807501e6367c2a7876f018e168a05ccddd006e036c73e804d0c12095c15b827f10b2455c8df8471019a50ac05c81311cad036e01b8279180d02b6a1d8e9a814f04c473240a388aa12c445a85110b9201bc056818919b60e02010c40902f619f4b31810129460084a1540358dae00d2044ce6b006e036a02ed16d00b9000e74980a30112041c00180a680671154019400381fa03dc794806b00063ac207bc0f7014f114c6d18033ab9e01ac04b8493009650d499580a723aa00cc46640f79cf648f43dd9065096a025ca00811d01ee407a08ec7732479041e04480dc81ef1b5c22f80c901ed022674980a311aa3a4c05180890016106c6a940899d26028c07e80891cd600dc09b80b881132354005808881fb451c74e40fb8dae060a077c49f0a9e10f2061c49f2879028e74980c301463a72073c0351f4502b625885c9116a14444ac8015003e259cb1a40a3815a028c0548037002e002c8508c06815b02b420340a38146032e00580a91b35030e7498ded001602a46f240b98e8e032a056c6d508aa18a430482570cb902a625986d50c5206e44838166814743340938e9d062a3a54259804b0daa18a40b384cd120d022600b8ec2808f5044023407980f2021e25a806b0a2a1444225406782c200f6258803c80c7153c94140478daa18a425991e902ce008415c83df120e1b1c2439328807b449c28885690042170c8f28124805b095c07d40278016503c6dc400580521e840168029000a07fc0338225007a00a489a8005004e018c023806780ce00b4060407f80163f5a033c03d005244d4002802700ce018e36c81690b92090c031405980b23902033c02d007a002c8ba80a31bc9011e014802d08c644d400281ff008d00f60148463226a00140138107007a097487e8609236e27ac97987dd00c60eec1d1847508ee1b6455a870c807b00a482a802d226a00140ff803d044a00a400281ff226a00b482a803d08c6011e0058dc71b1609b4033403d83f604cc01e8ea6800b001482a80288067039c0194005800a00b60148047004e00b42104005800a0302016c63f0c96268c2389432800b00a4023802708c20014210863f0c96268c2389040800b00140138029005a44d43d0846100fe44d43d084610482099c033407f9b6e019e00580ad1b8d00b62308ff30c964202002c00b005244d403380050f4211840168fef02fe3e92016c029226a026c03f80290f4244d4005809b0112030c75f40299d1e00a4016800b036e3ea2014c029005a) (ReplayFast.packedGroup 6 0x130ca258207028a218442f823b0466078481e8013209e4b3406a925c817b000c22888071a6a000c00c80bd08a20304062c4592911030600180191b3a02f422880c108b21b5c5d040c188a235fcb23922700ce35aa05ec423017a030404c8d408183068c02984a108a2130c103814510be0cec81e904f259a0f4406b82a7217902f669784a1017300ec2289293028a138407993ec8033000c00c8075a5ca101200cc003003201d4054d2e51b4501d69728451082e199c02a92f110be01d435a8d472c3e357a03acd7b2676587c6e588531acd006600192e51b46000c972859300760064228866725e2512c42f88630bb61ec403a8175295e105c8938d570a9e21bc69740758cce1144978885f207a218443a803b289617742f19293082e34f40488053040e05140ad904f259a533c19d868707a2035c153872729b5006600192e508a200640058dc921b6362a00cc00300324b9401d845100ea364c2f394552a9d01d620b90db00aa36346b786b52c3e357200cc00325ca164c22880191a86103c6c940198076114420b90db0cce4bc46c68d3328964a4c430809102b621d441585730d0d000e00c8cf100323e4405491d70032000c03f80b911aa01d205cc0a923ae01d400c80031fc6002c7eb80b900c63f7a054c075015202f4060804d0976123c04b84f0818302f400b801900ea2354060800b1fb63d7c93387b710c20314a7684c4818b02f403a85ff0151030646a8224817b006406080a9297a02a403a8019017a022c00593fb1fb502f6005808b1b4e3f7406d8f5e8173002ca008fd680eb01d48eb80a880eb00640548075075e030203ac0a90032002c03a8e251a6e52f47168e0301724fec71540b98016389413c80c480eb02a427480cb0152006405e8053001601d40638fd91fba58a405c8e6a818f031c03ac00b1b4e01d46d540cb803202a400595891f2501b6259884108aa3c040dc86290c122ad48db806d0a36147428f8aef0cbe084caf682ac8153000c7ca8019803232ea03cc497012a1ca417a85c50cea24fc9224027a53a12d40c78079096a49e4159806b2352529c0a7840b02021aaa00cc0190006009c0c091d7011d009e00c8003004d016e36b805a804f3a4c02591d91d2d006601380190152060400b8ebb0966005c36a862908b203c40b389070cca205c38e95c90cb2095c2ed89f5242502a6054801881933c9ca058fc0815302a420340278032032c0138019019634e40058db90966011c314941108b2358c21f8dbd0ab613f40fc40998dae046a037c5c5272d006600c8e92804b116489385c90a22435403789eb0c6a181c5ae85408033000c00c8025011e026406493fb1cd6002c76280551d8503269fd80dd09d24ff427985cb0016123c957845f0bb617dc302842f149a0054790858f294642840a8868d06d6036414d80c91f49026604793fb013239ac0058dc700aa372204cc08f1b4613a404c800b1b8d0266250848f0cce172c27992af08be176c2fb8605149a3c842c781510e820a6c34188a9109e366c227929509fa150c2a081bf0c8e11e2012c0190006009404c80ce81a3128490140cf891e12d404b8455019e06a4ae7930124fe189406880370cf21cbc65b8127070a3b42068c0970352356204cc0990049031680c85db01b102b6980844909fe0cca04cc48f096a025c22a94bd019e4c0493f866501324064279850d0bb617643d5812720f61ef43db896d10c24d846108684813319ec04c94bd2032176c6d1867b00aa43848e1409988aa573c312862d096a025c067927f297a123c03594a72946102c12f86790e5e2ff42e5868d06a5009601284b500d611549808fbd0132145476a409984be1b5c05640259f7e01547918d9d01320094a534099a4f20a7c04c87bd0f6e22f443092c304424bc204cd2671ea90096205961f08aa182498091b710b2147c28d815d03a100660018019004a023c04c800b080a3ee4333855d0b8a117c0628bff024e22cc1aa907a804b000c012801881671154b004025ab123a5a00cc0030032023c012800b01663864005802b01a24054274800b1efa036e13c948501b10346029830100163b142e580370172297c2249421271609ec2048e908173002c95785db0bee181406c8a4d07fe09e413d8f6a8167023c04cc00b27f63b0a012c08f0436014c0058dc91b8a58a473593fd01c2359200cc0030132009424780b309e64764229901914be006400a8f35018e02e46f685db006e036413c8e051bee03446f787b31c19036681c89c0817340642ed91d9002a114c52f84f3091e4ff405c833d1c0a07cc6f640c788a6297c01580c701b603647c5929711c5036622991d9002a13cc79a801914be406424780d901a202d43e187b724ce3a3206cc0d913821ed481e940b1e51036e063845323b2005480c85db14be13cc24785cb017203644e087bd12da033c0fb40d984f209ec7b740c7a032176c2298a5f0cf6199c909827904f6031c7ab80532c524382063d1d9002a114c52f901909e6123c05c8e80816700946978d9f00eb114c27991d91e6a005400c9019091e00ac03a80b301a24c5405a40b380ea356c02990190bb6114c52f96291ade16c48e140759ab6406424784f30b96176c33380cf0b1e1d045888682804b386c02980251b3a00dc01580750b9a301ca378267024e0f0c5e18fbb2c52)))) (q (q (ReplayFast.packedGroup 6 0x1aca5180190006009402b804700b6012422880d10182407a02dc019002649e414f94a7081601aca5184b50006011c228805b09320a248c0810d00ee4dd49ea80671f4605cca064067810a46b487d405b80060064009802500ae529c02384510846016c14288cd02c24bc4a4e825910be13f442b80c31d99016ea53840b063e01aca5188cd24f222c47d288f30202016c17282e1063e116439083530cc61c54a86405b810a0dd48d6831726ea1c5c22c854a80af002c75f8057008e016a030c19b0642033202dc451018900b601686d70682173403080e680af002c7d994a708160c8403594a31f7a0126144802c808f479c203402d8dae5052012c013004a4e4420340258032004c04a8003005a015c0128047050a016c024889721fe11c40a3808700ce0372043c00b08a2105c35a80671cbd016e0538147014a02ac00a847120e20a7c74e800b08a2436c3cf861525aa3a12023c0030032004c0168057004a11440238897050211c402d80c501b9019e03588cd010e112c2208447045203aa02dc03b0016114425092f1034a218443185db11021ec4a579071053e1e7c30a92d51cd63b0452d8eac808f000c00c8013005a015c01284511d3a436c9788f4f10c222047898a5b1ead0096a508025050a011c44b90ff08e2051c765800b0076114420b866725e2069442f88630bb61ec442c94af1daa02ec07680ad201a214c783404788a2011a012d4a108a2105c023889708e200947df889708e20a0401d845125e2069443388630bb622f43d894af20e246a405d947f053e0acc0c5825315a2082c3b587ef2726173487d402580163eec0128f0f1e0e01ac46680ad01da112a02bc02d0032004c001805b00ce0a14aee80a700ae479c06e40a788a2029c74e4067817a019c05c40bf80d6492205ec4b908a20644a3d8569017e23bc8a08ec70b861484291822a817311440538ef108a2029c0058451017a02e48f38f80817b479c7fa40b9a0c621248328176814f105c35a90db1db1016e009802d00160064001805b050a029c85880578076114425092f1034a218c2ed87b110b2015a053c00b2162002c22890db23ce3dea02dc45100b6011c033c15921fd016e0058191119a3afa02bd4af094d011e7df90db1ea900b600c8013000600ec22888b1268200b402b898d008e51542f38e7c80af000c00c8013268200b4228805721fe049c74c854f281a2184440857d0e9a3a4202bc0030032004c9a0802d1162000c01d8451008e5154a0685e710c23d3c44081771cad011e20b8ecf0d6a436c770402d88a222c400584171f7600947878f07035a4bc2012c0930ab6533c7df40138026009401680171c3d00b601280130006002c70c80470daa015c0168e0080af00ec22885e728aa3872023c00b2a71009600980170006009401e8200804b004c001801900a61144012800b00ae3a1401ec62909661b5422c81c501e21c74a878166804b0a0436a82570d71004e0098ddc8043105c97a88611102155490487d88027008400c80030026009401e8e7b00a61144b158ece807b000c01e842300b500f6023805308a204b402384511e92503442f903d0191009600180190042004c00584511cd63a54b23922700ce395a009c013004a029c228907903a63b3401e8e64814f39f405391810282395c2398e98814f0f247e04025808e009422881d31d9e00f47334025804a011c7ad4025808e00ec22885e728aa3f0a009c025002641e405340139cfa068c2518012814f128c00580b91d850096005804700ae029c140889708ee3b1412b8024814f128c00580b91f01015e251803b08a2161a023c4a3012200ec228841725e2533c94981a510c215cc43a815b2a41008670d8003008e0064010805308a2183c79140218042014c01d8451082e3ef424c828923021b5c42181410852176c34e86651f76217477540218076114433d8021011e11647aa8281131a210c5a684290d021da45d240478006006402380bd014e02547de84990dae4614ae586032916562c38884eb00ad029e05380c71c16392c36b82890016390401d84510986069443187b1224e1164028915f1885031e005859b014e00ec22880c71f0a3c5c7bd86d708b2144494981a5028a31cc37f9250818f029c02980910076114420b929309860694103814510be08ec11981e1207a1e6426780d523b63c8a05ec0a7017a0a0412b808f00761144893909d13d502f622880bd0626393205ecf5508a2436c2074047808e002c7d98fbd23d6477a012c2e90049011e0538047011d029e25184a11c99011e33d8451224e116400a81170ed22e9405c81968043114440f40198032000c2288021100e0cac00b92e51f79008600c8021281e1012010c0190006008400c800b2822366a010cd9d0016366c31484b30daa048420b804708b203c40b389070cca205c97a871d10c207141074019817a006400180cb019e008400580a7018e3ee2053c451094248fc73586d708464d0408d4021819e3f1422884a1247e3c9c0058451014e4d04809940d10c21edc947936902763c2c0108fa4814f1144b0f92f110c21edc053928e819f3ef4063808e8133108c04c40cb817a00640018da10016366c063c6d70846479c08d40c18a9e503442f88572a6d02f60018451100e368c0018451017a201c202401380a6024401d8451082e) (q (ReplayFast.packedGroup 6 0xc01d801700c2019c0158c9317ea00c2033c0b300c3004c0018ca9192e08dc672405d803633f202bd60b0036012201dc01b19fa00ec024c01319e9006e01380490096124c04a80390026000c16684551fe64cac2fb86050112006c2598f01043214741e381b910321cbc1ee873705820f6416a401b8026000c01c801b1c3e08347e240498026000c01c801b004e017470f8455236e18240248f010c52147428f851b00dd012616682c50092015a02ec01b0026000c01c8e1f1eb208dc6d04049854a3f1200dc01b27f6009a00dc0272c16009c22991550026000c1668039002e0b14895860127ee005445a801b00920174030806b00ce18fc222851f0a361804037cbbf17722be45dd833f2175019e0338b4280d718ec28e844480cf180459f890311fe4fdc00b86f300d6235c44c85ef00ce08dc097406ba16e442c5798fcb1665019e2f785eb0ba2019c69f80f51a79019e00b802b17e901865b48b31068618fc3298b5f16d61bdc5b7405d859a0b1411c807300ba0b3c7ab81290ee6270202ecb6915ea17bc7e58537111a2d7c63d8b6e809300ac16682c516ca017402484450a362e7202ec239059e53ec094401ba7ee13dc300912b003658e422984ef0dda45542488135040a45aa024cb390c7e2e82023c493096a025c22a8ff32b9e4c0499585f70c6a18cc1e3872f0a36017201cc02700d6210401c80268077005c01cc01300060b34045402da07a432c70b40279d26004e0098cba803312cc31491e908b2006487340138072114400980670946014c037802d004e00ec261885f207a413c0b08047016a01d479280610091011e0a4856301fe47b201dc4a300161144261885f207a413c0b082451d29009e0138053001600ec02380611cd658a46e24061896618a422c8061087d011e6c096291ba500ee013803b08a216cc2148053094649bc103814509860a8c169886710be222481e904f02c2035c02384b70b8a05e44da876b0f29011e0058046805b004c016806f0076114403385b30852014c251803900ee081c0a284c310be40f4966904f0546035c0bc85cd29122ef43288bbe80ef00ec22885b30852014c251800b0b36081c0a284c3046a08f4433885f111240f4966904f0546035c6ec817900ee2e6c73587971f6501de005952b1da101d625184510986217c81e8fc325ce3bc2037c1a30026019c2288053094649bc103814509860a8411e885f207a4a7c8274067805a004c166807b00163794228845917421b648f4862921ce0144030c03b08a2131c7238b9d10c6176c29187b122ba197a02dd33721aa014430a905d0f9204fa01cccbb002600b4166807b0071015e36c8b6c805b00b465d40558016005c7dc402d805a101a01ec0e31d3100b6016802f002600e6ae28ddc805b00bc22892f123ce06b474c4027894659fc22884a3258e081c42f82cf19b9009609583f50331008613b95748033014401c40139d1e000c01d8451002600640108497112e4a740138025002e0a2491b91df015600540a4800b005a1f5c97a88610f4610a42ed8ceb0176112c479930906420c3c0428eac805b044c2c040258006004c00c8021004e125c44b8451001604647db892f20c5008600c80130006008404c8017012e038a010c003001600940018013003200840168e9b00aa4b94035845100ae127ca06885f10ae00f415d86d5040618a44ca84fd0fc61b1a02bd1e91ba500f602a80a8805b00b4100802d1cd64b948a3824f007a4b9422884170b963b5c6af80930ab6533a01ed2e51b3d00b60168f2700d611449c894a72946102c3c185cb08b21c844568c74805b4b94228806b21ea41dc6d140218016000c010802580ea3eda010d1e70033377401280210026000c2288053003200b4b158e98805b48dc7354019804a000c016805308a258ac0058ecd1d82006401e8ece805b009401080130006015c73584510b662a6414084a3005a488202bc01300424b7c735402d9052418c72b816f1d110096016800300260084012800b022a3862016c003002600840168289004a171408a8e6b00920b8c2ae84970292261c8c78e628093002cb0d8e5e805b000c0098021004a125c04a802d009201e420385c50aba256435d819d00dd01260058025022a3b12016c00b004a006408a8fb6804b125c91b929d029e49f42e380ab11061384133874126a2212c3d1896d004a113471095211c3d009601d84a3044500860018451100e34d40108003004a014c2288d9f2c5635c2012c00b1b36004c00184510b9611645ce4021800611444038021002600b46a08025001634ec00b8048805b002c0098003005a366a024c49508b2044ca0d8c188043000c972800b009234ec01094111a850126001800b25ca366c001801325ca0084005803d008f3724016c06f0b8a0914893851108b20fa40b0919d26061c84b264025801605b469d402180064b9469a801989421144978885f207a436c0298207028a49bc82780d706760aa415388228027004c00580250032005c9c88fb68033009400580190026008474a80471d360a2424c80ab119a49e4159806b096a46a40248147031600b4a3f404980d612d48d480611199008600180190026009402b8047116201243eb800b040212641449181024e3ed4005803b08a251542ed80211cbd012600c80250212004ca53840b0642) (ReplayFast.packedGroup 6 0x10dc2df82671eae179c8e19248809300b40874047805a00cc0018fa30072011c8e88049009601347f38007203501360269360809700b40198d4b0072000c02391d11f460124251800300861314430886910ea1fd402593ad04ce01340e18f8a809b219c4c7886110ea199c010804d1ec5012e0258fe7039e3c42025c6670042012a026c2a513f1012e7b18ee104e20fc415286208093000c0028f2f1e3206347a54047805a00cc01c8fa30946002c7be8fd9007709b4262807d038500e600a8fac8067352c01980030086189c085814c806700b40018d4b0086098401c80331cd658a402890968073000c0218627021d00de35681650b5100ce0468002803b0074735403184da09c47b7402d800647bc203402b802a3ea2014c0151f21009e0a48594804700540c0401d8006005404680288037001473540199f263e7c15293b0802b101c0eb8003800632ea009c86710be22f481e81f4800f09c402440038046001c016801900060ebc20240038046001c2028007005a117c00c862909663c0495d80030c120adc8db847727fe147432c865f042601b401d8779215643ea001c019000e00b401180270006367478084fd1082014400a84b30c5213340194003800e00b400c84b3004e3c0427e86290056008c01881210026000c00d8d3d1a6606e42a7937104da08e4433885f131e215c00e82d88063002c0118007003200b446a8d9a8033001c00980030032008c018820d1a6900c600380231b45006600c8007006d009e00380230056367a00cc0230056001c6cf80631b45001e0138031005600640fd91d708be501c7f9932b0bb6138401c8119029a131400d80130006014cb14823904da002c430885f10c621d43fc903d0f621a2400392a903da05c44ba857b1f6500e600580130006006c80681bb1ef900668eb8013000600c422a80390c5212cc780849326563fcc30280950056070407888190a9a4ffc32591010a3a17dc1e387310e6e0134025849f098a217c00c80471c15013600980031d12011e11c82488073115488080310056004c001801b007201340238f5504da08e49d18e1a809b00ac018910100723efc22a804ba65613840254047a65613847f985db047e006a01cc0130006006c7e18f5704da08e49d18e1c8063011c01c8030808f00ac00591d708be4cac27080471f6a3afc025c01b26e221844408bb2808f117c9bc80468057008c015804b005a1154a0891e70036004c0018da300b634d2025c02b282200ac0259101009a004c00182cd003619ec36c801300060b34041404b80565044026804b0056004c001801b08b2015402d8e1680ab004c7d8404b805601340098003003619ec8669075009611542498431059a0b1414a83b321aa18cc31c809c809b479c0154049a9de04e44e6402b8046002c6cd801300163ea422f94071fe6176c01580130006002c00d811904da470c7dc402b805600da01dcb35156a2bba01bc00b0046366a015c0130016596c7d440238026000c00d809b04e600dc04f802b0f6e2184011803b03f6131201dc0130006006c1398037013e1ef44b6809b005a00ec024848f255e13cc2ed9437239d012604d80130006008c00d80370056002c33d8c3100b100ee0098003003609cc01b809f0f7a25b404d802d08be00ec24784f3267a575201dc09b0056023c00980030092006a011c037013600b401580230026000c00d8273013e1edc43087bd12da00ec95785db0d0a11a4262403b8016004c001801b18622fcc8064023813600ac01180130006006c1398037013e1edc430936101b9008e01d8ab5013600b4026845f0c12297c2e080130006006c1398037013e1ef44c78aef03c639aca208193016e12e404d829f147e41c40c881952382008c0ab83b704262f7c16b403b813600b40098003003609cc01b809f0f7a263c015800b00760154735805d00ae3e0202ec09b0026000c00d802d005600ec02a800b1cd6117c04b8273006e027c3de898f12da57549db8f7b00af0fec9d3405588be025c65a87bd12da0154aea81e30b92015c14f8827002a01a48dd805d08ea090c080405d8046005422f84cd016217dc5454057806e002c8378c311ef5015622f800b1f0241bc14f8827002a0124808848f2325012601b8c308057006c0098003005a012402a8273006e00ac420801523b2301c01b8c3117e63922015c037005646c202ac0130006012400d802d007632d43db88610f7641943de896d04e600dcac488b5282200540518c071c9a37fc09b959f08ce11a484592b2809300b40098003003600ec46a8cb50f6e21840059371017d00b6009800b1f52004c6cc801b0026000c01b8049005a2fcc7d6402d805a50447d8402d996a00b43da40498026012402a940f1b81015600d8013000609cc02491e700aa53ec22493791f610156a07936e8093004c6cc803b803612840098003006e46c200dc00b0076006c67b403b8016006c7db804927f600ea024c0490036004c8998180809300ecadc8017003601243eb80130006002c0828d9a8093006c02a801300060834005801b1c32004c001801b0016366c01b803b0c02128424884b908be10c400a80491cd6567c83893a51ef50126248800b1ea61284837826b053e0754a7d403b803600c60098180803306e400c401b80ba015c00d803126660122018c01b0026))) (q (ReplayFast.packedGroup 6 0x3a5a007c01300060024250800f007e0064acf80f90026003c01f84a10032567c0058fb30013000c0048097002612840008015007e007c2328407096a573c98086250a1a1d943a793710eae13d4a378861024e1edc0d3868a803f002400dc0970002005c01e401980060024085801a802b002c00480150246003e00a800b000600ac8f78fac8013000c0098019001e07342508009037a384a00cc0190b3600d400040198012387400191ef001d004e2038d4b000647c4008c0091bb9003e0a680098002005c0018009001e002c0e68ec4801f000c004804503ba02bc0008017003a003c301825d058a11949bd943f198e57bc00f92f3009e0a343e888d30fde2cdc5b186ef172a0a941539310801f000c004800104aa0a0c30186d719d64f5c0ec80010c0627ac0018081008a005c232928a801300240178000801b0194000800b002e4922003c00700820002004c007003a128c00a80030012003400791ef25f6567c008823701ca3e0a008d59f1d45003e0068009000e007400584a3002a003c11b8f7128a63dea007c00b094600547e6945300fd003600e84a30002000c006800f01ca00440098019079a131442f903d23e6058c776401981ca0a942518fa30d1e4ec2009c01d001e03946cf8011801e007400584a30002000c8f7840500220f34262885f207a47cc0b18ee88023000c8f7801d001a001c00584a300261312007c01d0012001c25184c510be004400e8007001200347cb800b0946000400191ef1b4e0f8c02184c50356004a006c009000e0074251800100060034021800f054a039408c806523de116c7c18c3b098a3b8443388690356263c3fa8fa307e204e416e91cb036500260038009003208dc7474019800e007400580031cfe03941c48f5280130074000800300120a9407280190042010c472802500463e8a012c0010006008402188e5003a006400482a5000e068c2e281db062e10443e8936118ae219c4c7944103ca0b72011d3b1131e2bfa010c01d001203941528007015e367c0d18001002e17145b38bbd07f62e443e6831f0591006600e800901ca3d5c0008003000e003402188e500120a9400e800b034602bc00b91ef0b8a3dac1f880191dba06140108691058a104462a4019804a0072006c00301a647bc0064009800e007400584a30006003c00c8023004e019422d80091f2d009e0008003008623940058fd900264dc2011c251000500662518003044a01948f7845b001236aa009c867131e0062007c0071e99003600e8d8501ca363a003c00300024a8400a8007080d00260b593710ede219c42f88bd10ae3d1401b40078dae47bc08d40019d36001400195bf1bba000c20381cd0001001600a8e928003000425182f31cf900060008d4b000a000c8f88ddc800b000400180232b7e0532000c003000200cc0168d4b001a0024002840723a23a72002c003000a0394087845d0006019407284a31f76001c61d84c51f463bb44339291117a11c4a96813e800b000c0028013001e3c8a009c003000a3c92004c00d000200b401980031a96010c9d780130062009c0b5937110d21fd420391d1042a3e9c0798008804f002c0018fb523a23f0a009cd4b00024ebc00684a3005a0a9400980e51f461a3c4fc4013801a128c0168033000600140098f248043125c013400d80663a3a000c0031a96000401480212b7e00e49b8886110ea01240238d4b0002003401480210006002cadf803926e2218443a80490076179c136849f184e3902024c0032b7e474c7004029800200cc00180292b7e384a023d1d11c4100ee2ba8e108073000c0168d4b00020084adf8e1c8043002c00a80030412005470b400d9a9600cc24b834f00050006019800300e200e4010803102d658a49b8800b001a0004430885f10d221d43fc87a3207a215c3fa92c900760394023804904da0132024c00b0095011e01c8033006205ac9b8885f207a4b2400580af008d00ee018937110be002c0018049002300447ca40318036000a010c021007202bc01980031a9601c42df8267001600c40b5962926e20034000886110be21a443a87f90f4640f442b87f5259200ec0238049009a012e1cd800280933e6c8e88f92808f0054001821d185900ee0b592c9015e005435280e5238630b42f38f4c8063000c019801a8043000c02491d1086e00cc01c8047094601c401d816b2c521314006800110c2217c43488750ff21e8c81e88570fea4b24010804b00623a34026c5e7297e07c40f791ff08da0b4c20f80a10361012e7b38f8f0bce0cb40f88689072a0e2c0d740218066128c01d8039098a218443a80470cce03947c780211e9900ee001804923a200cc01c8047094600140258f371e6200ec78d404b806600e402384a3000600140258f150027004c9b0404b8bce0cb48e14049805a00cc01c80470946000c0028e6b0016012420887d10b9a1da463687491ed63fbc2f3832d184d01260018033000a39ac01c816b0946131443487f51a96010c3e881af024e0842023c015065e000c01191d10946011c26280af002a000c8e8816b10be40f461692c8808f000c00280151e7a091c79940278ac6009a01cc02d0066000c01c804900ca47440238eb1082e128c0488667098a4ad443088750f463d5c2f391ff23a61a0c2b98fde808f00b46a580470072000c02491d100ca) (q (ReplayFast.packedGroup 2 0x60048001002e001c009801d00164044008800300be449ca508005007e061a003c00f093e00040088407096a002400b80070026000c23295cf0c4a025c980850d0e9e13d43ab8765003a001401f8bf528de049c15a8bed05623a32007c01b0021001e003800980260024007801926e221843db8015254a) (ReplayFast.packedGroup 0 0x4c00e800500024a943db886126e2101c00180090019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36571 : (runProg 6 (evenMask 217) (s36571,get4 s36571 0) p36571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h48 h52 h56 h72 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have good : Claims4 f s36571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,Z7754,(R u1 Z3 1)⟩,⟨Z924,(R Z4341 u48 48),Z924,Z924⟩,⟨Z1635,(R Z5153 u56 56),Z1635,Z1635⟩,⟨(R u116 Z2579 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z181,Z3743,Z181,Z181⟩,⟨Z1133,Z4566,Z1133,Z1133⟩,⟨(R u101 Z1897 101),(R (R Z5848 u48 48) u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2771,(R (R Z7204 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z3986 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1322,(R (R Z4752 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2188,Z6819,Z2188,Z2188⟩,⟨(R u57 Z2955 57),Z7356,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z755,Z4138,Z755,Z755⟩,⟨Z1508,(R (R Z4838 u8 8) u72 72),Z1508,Z1508⟩,⟨(R (R Z2355 u38 38) u48 48),Z6944,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R (R Z3260 u123 123) u128 128),Z7537,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z4408 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5273 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7105 u21 21) u85 85),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3787,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1154,Z4612,Z1154,Z1154⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6731 u10 10) u74 74),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2804,(R (R Z7229 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨Z668,(R (R Z4014 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1381 91),(R (R Z4769 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2254 108),Z6853,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7414 u21 21) u85 85),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z776,Z4192,Z776,Z776⟩,⟨Z1530,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1530,Z1530⟩,⟨Z2401,(R (R Z6968 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3331,(R (R Z7582 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1012 u52 52),Z4468,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1813,(R Z5466 u48 48),Z1813,Z1813⟩,⟨(R u116 Z2681 116),Z7139,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z352,Z3830,Z352,Z352⟩,⟨(R Z1195 u85 85),(R (R Z4660 u48 48) u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48),(R (R Z6754 u10 10) u74 74),(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48)⟩,⟨Z2850,(R (R Z7260 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z699,(R (R Z4044 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1421 91),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z6898,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z7456,Z3158,Z3158⟩⟩,⟨⟨Z816,Z4234,Z816,Z816⟩,⟨Z1549,(R (R (R Z4887 u8 8) u48 48) u72 72),Z1549,Z1549⟩,⟨Z2433,Z6999,Z2433,Z2433⟩,⟨Z3382,(R (R Z7624 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1034 116),Z4520,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1859 108),(R Z5659 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2698 116),(R (R Z7182 u10 10) u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1228,(R Z4712 u56 56),Z1228,Z1228⟩,⟨Z2117,Z6794,Z2117,Z2117⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7315,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,⟨Z1476,(R (R Z4814 u8 8) u72 72),Z1476,Z1476⟩,⟨(R u101 Z2310 101),Z6920,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3206 u128 128),Z7506,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z887,Z4294,Z887,Z887⟩,⟨(R u91 Z1591 91),Z5074,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,(R (R Z7042 u10 10) u74 74),Z2551,Z2551⟩,⟨Z3452,Z7675,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3515,Z7761,(R u1 Z7 1)⟩,⟨Z930,Z4360,Z930,Z930⟩,⟨Z1646,(R Z5165 u48 48),Z1646,Z1646⟩,⟨(R u116 Z2583 116),Z7086,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z191,Z3750,Z191,Z191⟩,⟨Z1137,(R Z4576 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1902 101),(R Z5871 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7210 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z3992 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1344,(R (R Z4756 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2195 u44 44) u59 59),Z6826,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2975 121),Z7365,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z760,Z4148,Z760,Z760⟩,⟨Z1512,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1512,Z1512⟩,⟨Z2369,Z6949,Z2369,Z2369⟩,⟨(R u64 Z3268 64),Z7558,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4420,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1735 u38 38),Z5337,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2626 116),Z7113,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3810,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1168,(R Z4624 u48 48),Z1168,Z1168⟩,⟨(R u37 Z1971 37),Z6738,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,(R (R Z7236 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨Z673,(R (R (R Z4021 u8 8) u48 48) u72 72),Z673,Z673⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z4780 u8 8) u56 56) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2258 108),Z6872,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R (R Z7421 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z783,Z4200,Z783,Z783⟩,⟨Z1535,(R (R (R Z4869 u8 8) u48 48) u72 72),Z1535,Z1535⟩,⟨(R Z2407 u48 48),Z6976,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3339,(R (R Z7588 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z4482,Z1016,Z1016⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨(R u116 Z2685 116),Z7158,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3840,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1199,Z4676,Z1199,Z1199⟩,⟨Z2064,(R (R Z6761 u10 10) u74 74),Z2064,Z2064⟩,⟨Z2855,(R (R Z7280 u10 10) u74 74),Z2855,Z2855⟩⟩,⟨⟨Z706,Z4052,Z706,Z706⟩,⟨(R u91 Z1425 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),(R (R Z6903 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 Z3173 64),Z7480,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z825 u72 72),Z4250,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2468 108),Z7007,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3388,Z7634,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,Z4530,Z1106,Z1106⟩,⟨(R u37 Z1880 37),(R Z5713 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R (R Z7188 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,(R Z4720 u56 56),Z1234,Z1234⟩,⟨(R (R Z2140 u10 10) u44 44),Z6800,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z732,Z4100,Z732,Z732⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4820 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),Z6927,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3210 u128 128),Z7512,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z898,Z4304,Z898,Z898⟩,⟨(R u91 Z1598 91),Z5093,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2561,(R (R Z7048 u10 10) u74 74),Z2561,Z2561⟩,⟨Z3463,Z7685,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3542,Z7785,(R u1 Z16 1)⟩,⟨Z934,Z4374,Z934,Z934⟩,⟨(R Z1656 u128 128),(R Z5177 u48 48),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2587,Z7093,Z2587,Z2587⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3763,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z4586,Z1141,Z1141⟩,⟨(R u101 Z1937 101),Z6717,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2794,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z619,(R (R Z4000 u8 8) u72 72),Z619,Z619⟩,⟨(R Z1355 u89 89),(R (R Z4760 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2201 108),Z6833,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2979 121),Z7390,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4160,Z765,Z765⟩,⟨Z1516,(R (R (R Z4852 u8 8) u48 48) u72 72),Z1516,Z1516⟩,⟨Z2377,Z6956,Z2377,Z2377⟩,⟨(R u64 (R Z3287 u48 48) 64),(R (R Z7568 u21 21) u85 85),(R u64 (R Z3287 u48 48) 64),(R u64 (R Z3287 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R Z4444 u48 48),Z989,Z989⟩,⟨Z1761,Z5387,Z1761,Z1761⟩,⟨(R Z2646 u123 123),Z7119,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z321 u8 8),Z3816,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1174 u21 21),Z4640,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1995 101),Z6745,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2830 u56 56),(R (R Z7243 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z680,(R (R Z4028 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1397 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z6885,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),Z7432,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4210,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1539,(R (R Z4874 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2418,Z6982,Z2418,Z2418⟩,⟨Z3353,(R (R Z7595 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u116 Z1025 116),(R Z4498 u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u40 Z1831 40),(R Z5505 u56 56),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2690 116),Z7165,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3859,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1203,Z4690,Z1203,Z1203⟩,⟨(R u57 Z2076 57),(R (R Z6766 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2886 116),(R (R Z7290 u10 10) u74 74),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z713,Z4064,Z713,Z713⟩,⟨(R u91 Z1429 91),(R (R Z4805 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2281 37),(R (R Z6907 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,(R (R Z7491 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R Z829 u72 72),Z4266,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1570 27),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),Z7028,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3410,Z7647,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z1110,(R Z4540 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1889 101),(R Z5749 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2732 101),(R (R Z7192 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3891,Z560,Z560⟩,⟨Z1242,Z4732,Z1242,Z1242⟩,⟨Z2148,(R (R Z6806 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u57 Z2947 57),(R (R Z7330 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z742,Z4112,Z742,Z742⟩,⟨Z1500,(R (R Z4824 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2329,(R (R Z6933 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u64 Z3221 64),Z7522,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z908,Z4312,Z908,Z908⟩,⟨Z1620,(R Z5111 u56 56),Z1620,Z1620⟩,⟨(R Z2565 u52 52),Z7057,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3472,Z7700,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7834,(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4400,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5206,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2613,(R (R Z7098 u21 21) u85 85),Z2613,Z2613⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3780,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),Z4598,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1941 101),Z6722,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z2800,Z2800⟩⟩,⟨⟨Z642,(R (R Z4008 u8 8) u72 72),Z642,Z642⟩,⟨(R u27 Z1364 27),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2222 u123 123),Z6845,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨Z772,(R Z4174 u56 56),Z772,Z772⟩,⟨Z1526,(R (R Z4858 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2381,(R (R Z6961 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3317,(R (R Z7575 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R Z4454 u56 56),Z1001,Z1001⟩,⟨Z1773,(R Z5402 u48 48),Z1773,Z1773⟩,⟨(R u116 Z2677 116),Z7131,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3822,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1183,(R Z4652 u48 48),Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R (R Z6750 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,(R (R Z7252 u10 10) u74 74),Z2841,Z2841⟩⟩,⟨⟨Z687,(R (R (R Z4036 u8 8) u56 56) u72 72),Z687,Z687⟩,⟨(R u27 Z1401 27),(R (R Z4789 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),Z6891,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),Z7448,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,Z4222,Z809,Z809⟩,⟨Z1543,(R (R (R Z4883 u8 8) u48 48) u72 72),Z1543,Z1543⟩,⟨Z2429,Z6992,Z2429,Z2429⟩,⟨Z3375,(R (R Z7603 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z4512,Z1029,Z1029⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5604 u56 56),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2694 116),(R (R Z7176 u10 10) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3863,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4702,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2100 121),Z6770,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7307 u21 21) u85 85),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z720 u74 74),Z4078,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z4810 u8 8) u72 72),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u37 Z2290 37),(R (R Z6914 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3202,(R (R Z7498 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z866 65),Z4280,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z5038 u48 48) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,(R (R Z7038 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3437,Z7655,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨(R u101 Z1893 101),(R (R Z5798 u48 48) u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2748 u85 85),(R (R Z7199 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z3980 u8 8) u72 72),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1250 u72 72),(R (R (R Z4744 u8 8) u48 48) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2160,(R (R Z6812 u21 21) u85 85),Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z7343,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z751,Z4122,Z751,Z751⟩,⟨Z1504,(R (R Z4828 u8 8) u72 72),Z1504,Z1504⟩,⟨(R (R Z2350 u38 38) u48 48),Z6937,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3252,Z7529,Z3252,Z3252⟩⟩,⟨⟨Z918,Z4326,Z918,Z918⟩,⟨(R u64 Z1625 64),Z5128,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u116 Z2571 116),(R (R Z7069 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3489,Z7735,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,Z7756,(R u1 Z4 1)⟩,⟨Z926,Z4346,Z926,Z926⟩,⟨Z1640,Z5155,Z1640,Z1640⟩,⟨(R u116 Z2580 116),Z7083,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3746,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1134,Z4568,Z1134,Z1134⟩,⟨(R u101 Z1898 101),(R (R Z5849 u48 48) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7205 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3987 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1329 u25 25),(R (R Z4753 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2191 u44 44) u59 59),Z6820,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u57 Z2956 57),Z7357,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z757,Z4140,Z757,Z757⟩,⟨Z1509,(R (R Z4839 u8 8) u72 72),Z1509,Z1509⟩,⟨Z2358,(R (R Z6946 u21 21) u85 85),Z2358,Z2358⟩,⟨(R (R Z3262 u123 123) u128 128),Z7552,(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4412,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1712,(R (R Z5294 u48 48) u56 56),Z1712,Z1712⟩,⟨(R u116 Z2621 116),Z7108,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3789,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1156,Z4616,Z1156,Z1156⟩,⟨(R u40 (R u37 Z1962 37) 40),Z6734,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2805,(R (R Z7232 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨Z669,(R (R Z4016 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1387 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2255 108),Z6854,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,(R (R Z7417 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z777,Z4194,Z777,Z777⟩,⟨Z1531,(R (R Z4865 u8 8) u72 72),Z1531,Z1531⟩,⟨(R Z2403 u48 48),(R (R Z6969 u21 21) u85 85),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3333,(R (R Z7583 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u52 52),Z4472,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1814,(R Z5469 u56 56),Z1814,Z1814⟩,⟨(R u116 Z2682 116),Z7140,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,⟨(R Z1196 u85 85),(R Z4664 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R Z6755 u10 10) u74 74),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨Z2852,(R (R Z7262 u10 10) u74 74),Z2852,Z2852⟩⟩,⟨⟨Z700,(R (R Z4046 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1422 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z6899,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 Z3161 64),Z7458,(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩,⟨⟨Z819,(R Z4238 u56 56),Z819,Z819⟩,⟨Z1550,(R (R (R Z4888 u8 8) u48 48) u72 72),Z1550,Z1550⟩,⟨Z2434,Z7003,Z2434,Z2434⟩,⟨Z3384,(R (R Z7625 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),Z4522,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1860 116),(R (R Z5689 u48 48) u56 56),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2699 116),(R (R Z7183 u10 10) u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3873,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,(R Z4714 u56 56),Z1229,Z1229⟩,⟨Z2122,Z6795,Z2122,Z2122⟩,⟨(R u121 Z2931 121),Z7317,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4090,Z726,Z726⟩,⟨Z1483,(R (R Z4815 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u101 Z2311 101),Z6922,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3207 u128 128),Z7507,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z890,Z4296,Z890,Z890⟩,⟨(R u91 Z1592 91),(R Z5081 u48 48),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,(R (R Z7043 u10 10) u74 74),Z2558,Z2558⟩,⟨Z3456,Z7676,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7766,(R u1 Z9 1)⟩,⟨Z931,Z4364,Z931,Z931⟩,⟨Z1649,(R Z5168 u56 56),Z1649,Z1649⟩,⟨Z2584,Z7089,Z2584,Z2584⟩⟩,⟨⟨(R Z192 u72 72),Z3754,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1138,Z4578,Z1138,Z1138⟩,⟨(R u101 Z1903 101),Z6713,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2781,(R (R Z7212 u10 10) u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z3994 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1348,(R (R Z4757 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u108 Z2197 108),Z6827,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),Z7367,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,Z4150,Z761,Z761⟩,⟨Z1513,(R (R Z4846 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2371,Z6950,Z2371,Z2371⟩,⟨(R u64 Z3271 64),Z7559,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4428,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),(R Z5359 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2627 116),Z7115,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z297 u72 72),Z3811,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1169 u21 21),Z4628,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1972 37),Z6739,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R (R Z7238 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z674,(R (R (R Z4022 u8 8) u48 48) u72 72),Z674,Z674⟩,⟨Z1394,(R (R Z4781 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2259 108),Z6876,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3129,Z7424,Z3129,Z3129⟩⟩,⟨⟨Z789,Z4202,Z789,Z789⟩,⟨Z1536,(R (R Z4870 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2411,Z6977,Z2411,Z2411⟩,⟨Z3341,(R (R Z7591 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R Z4488 u48 48),Z1018,Z1018⟩,⟨(R u40 Z1819 40),(R (R Z5490 u48 48) u56 56),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2686 116),Z7160,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3841,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1200 u85 85),(R Z4680 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6762 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2856,(R (R Z7281 u10 10) u74 74),Z2856,Z2856⟩⟩,⟨⟨Z707,Z4054,Z707,Z707⟩,⟨(R u91 Z1426 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u64 Z3174 64),Z7481,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z826,Z4252,Z826,Z826⟩,⟨(R u27 Z1559 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2474 108),Z7022,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3390,Z7640,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z4532,Z1107,Z1107⟩,⟨(R u37 Z1881 37),(R (R Z5734 u48 48) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z4724,Z1236,Z1236⟩,⟨(R (R Z2141 u10 10) u44 44),Z6801,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z733,Z4102,Z733,Z733⟩,⟨(R Z1496 u89 89),(R (R Z4821 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2320 101),Z6929,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨Z901,Z4306,Z901,Z901⟩,⟨Z1603,(R Z5095 u48 48),Z1603,Z1603⟩,⟨(R Z2562 u52 52),(R (R Z7050 u10 10) u74 74),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7788,(R u1 Z18 1)⟩,⟨Z935,Z4380,Z935,Z935⟩,⟨(R Z1657 u128 128),Z5181,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2592,(R (R Z7095 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3775,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1142 u85 85),Z4588,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2797,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z621,(R (R Z4002 u8 8) u72 72),Z621,Z621⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z4761 u8 8) u48 48) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2203 108),Z6837,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2980 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,(R Z4164 u48 48),Z768,Z768⟩,⟨Z1518,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1518,Z1518⟩,⟨Z2378,Z6957,Z2378,Z2378⟩,⟨(R u64 (R (R Z3288 u48 48) u56 56) 64),(R (R Z7569 u21 21) u85 85),(R u64 (R (R Z3288 u48 48) u56 56) 64),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,Z4446,Z992,Z992⟩,⟨Z1762,Z5394,Z1762,Z1762⟩,⟨(R u116 Z2674 116),Z7122,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3817,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1180,Z4642,Z1180,Z1180⟩,⟨(R u101 Z1996 101),Z6746,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2831 u56 56),(R (R Z7246 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z681,(R (R Z4030 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1398 27),(R (R Z4786 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z6887,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),Z7434,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4212,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1540,(R (R (R Z4876 u8 8) u48 48) u72 72),Z1540,Z1540⟩,⟨Z2420,Z6983,Z2420,Z2420⟩,⟨Z3359,(R (R Z7599 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,(R Z4500 u56 56),Z1026,Z1026⟩,⟨(R u108 Z1846 108),(R Z5535 u48 48),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2691 116),(R (R Z7173 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨Z1206,Z4692,Z1206,Z1206⟩,⟨(R u57 Z2080 57),Z6767,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2889,(R (R Z7294 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z717,Z4066,Z717,Z717⟩,⟨Z1446,(R (R (R Z4806 u8 8) u48 48) u72 72),Z1446,Z1446⟩,⟨(R u37 Z2284 37),(R (R Z6908 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3193,(R (R Z7492 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z830,Z4270,Z830,Z830⟩,⟨(R u27 Z1571 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2499 57),Z7029,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3432,Z7649,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3713,Z161,Z161⟩,⟨Z1111,Z4544,Z1111,Z1111⟩,⟨(R u101 Z1890 101),(R Z5764 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2734 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,(R (R Z3974 u8 8) u72 72),Z565,Z565⟩,⟨Z1245,(R (R Z4735 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u108 Z2154 108),(R (R Z6807 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),Z7333,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z744,Z4114,Z744,Z744⟩,⟨Z1501,(R (R Z4825 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2335,Z6934,Z2335,Z2335⟩,⟨Z3227,Z7525,Z3227,Z3227⟩⟩,⟨⟨Z909,Z4318,Z909,Z909⟩,⟨(R u64 Z1621 64),Z5112,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2567 u52 52),Z7058,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3473,Z7702,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7835,(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4402,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5207,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2615 u52 52) u59 59),(R (R Z7101 u21 21) u85 85),(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨Z247,Z3783,Z247,Z247⟩,⟨(R Z1146 u85 85),Z4600,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1958,Z6725,Z1958,Z1958⟩,⟨Z2801,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z645,(R (R Z4009 u8 8) u72 72),Z645,Z645⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4765 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2250 108),Z6846,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7409,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z773,Z4182,Z773,Z773⟩,⟨Z1527,(R (R Z4860 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2382,(R (R Z6962 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3319,(R (R Z7576 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R Z4456 u56 56),Z1003,Z1003⟩,⟨Z1787,(R Z5413 u56 56),Z1787,Z1787⟩,⟨(R u116 Z2678 116),Z7132,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3823,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1184,(R Z4656 u48 48),Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2843,(R (R Z7254 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z691,(R (R Z4038 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1402 27),(R (R Z4790 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),Z6892,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3149 121),Z7450,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z810,(R Z4228 u48 48),Z810,Z810⟩,⟨Z1544,(R (R (R Z4884 u8 8) u48 48) u72 72),Z1544,Z1544⟩,⟨Z2430,Z6995,Z2430,Z2430⟩,⟨Z3376,(R (R Z7618 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1030 116),Z4514,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1853 108),(R Z5613 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2695 116),(R (R Z7177 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3864,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4704,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),Z6774,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),Z7309,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z721,Z4080,Z721,Z721⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4811 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u37 Z2291 37),(R (R Z6915 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3203,(R (R Z7499 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z4288 u48 48),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1585 91),(R Z5053 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,(R (R Z7039 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3439,Z7657,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3721,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1115,Z4556,Z1115,Z1115⟩,⟨(R u101 Z1894 101),(R Z5812 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,(R (R Z7200 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z3982 u8 8) u72 72),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1251 u72 72),(R (R (R Z4747 u8 8) u56 56) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2168 u74 74),(R (R Z6813 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2952 57),Z7344,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z752,Z4124,Z752,Z752⟩,⟨Z1505,(R (R (R Z4831 u8 8) u48 48) u72 72),Z1505,Z1505⟩,⟨(R (R Z2351 u38 38) u48 48),Z6940,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3257,Z7533,Z3257,Z3257⟩⟩,⟨⟨Z920,Z4328,Z920,Z920⟩,⟨(R u64 Z1626 64),Z5129,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2573,Z7072,Z2573,Z2573⟩,⟨Z3491,Z7736,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,Z7757,(R u1 Z5 1)⟩,⟨Z927,Z4348,Z927,Z927⟩,⟨Z1643,(R Z5161 u56 56),Z1643,Z1643⟩,⟨(R u116 Z2581 116),Z7084,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3747,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1135,Z4572,Z1135,Z1135⟩,⟨(R u101 Z1899 101),(R Z5859 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7206 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z608,(R (R Z3988 u8 8) u72 72),Z608,Z608⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4754 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6823,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2973 121),Z7360,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,⟨Z1510,(R (R (R Z4842 u8 8) u48 48) u72 72),Z1510,Z1510⟩,⟨Z2367,Z6947,Z2367,Z2367⟩,⟨(R Z3263 u123 123),Z7554,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4414,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1726,(R Z5309 u56 56),Z1726,Z1726⟩,⟨(R u116 Z2623 116),Z7109,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3791,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1158,Z4618,Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R (R Z6735 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R (R Z7233 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z670,(R (R Z4018 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1388 91),(R (R Z4774 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),Z6869,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),(R (R Z7418 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z778,Z4196,Z778,Z778⟩,⟨Z1533,(R (R Z4866 u8 8) u72 72),Z1533,Z1533⟩,⟨(R Z2404 u48 48),Z6972,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3335,(R (R Z7585 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1014 u52 52),Z4476,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1815,Z5473,Z1815,Z1815⟩,⟨(R u116 Z2683 116),Z7142,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3835,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1197 u85 85),(R Z4668 u48 48),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48) u56 56),(R (R Z6758 u10 10) u74 74),(R (R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48) u56 56),(R (R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48) u56 56)⟩,⟨Z2853,(R (R Z7263 u10 10) u74 74),Z2853,Z2853⟩⟩,⟨⟨Z701,(R (R Z4048 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1423 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),(R (R Z6901 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u64 Z3170 64),Z7459,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z822,(R Z4240 u56 56),Z822,Z822⟩,⟨Z1553,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1553,Z1553⟩,⟨(R u108 Z2462 108),Z7004,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3385,(R (R Z7630 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4524,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5704 u56 56),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2700,(R (R Z7185 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z546 91),Z3875,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1231,(R Z4716 u56 56),Z1231,Z1231⟩,⟨Z2134,Z6796,Z2134,Z2134⟩,⟨(R u121 Z2932 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,(R Z4096 u48 48),Z728,Z728⟩,⟨Z1489,(R (R Z4816 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u101 Z2313 101),Z6923,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3208 u128 128),Z7509,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z894,(R Z4298 u56 56),Z894,Z894⟩,⟨(R u91 Z1596 91),(R Z5084 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2559,(R (R Z7044 u10 10) u74 74),Z2559,Z2559⟩,⟨Z3460,Z7679,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3538,Z7782,(R u1 Z10 1)⟩,⟨Z932,Z4366,Z932,Z932⟩,⟨(R Z1654 u128 128),(R (R Z5174 u48 48) u56 56),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2585,Z7090,Z2585,Z2585⟩⟩,⟨⟨(R Z193 u72 72),Z3756,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1139,Z4580,Z1139,Z1139⟩,⟨(R u101 Z1904 101),(R (R Z6714 u10 10) u74 74),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2790,(R (R Z7213 u10 10) u74 74),Z2790,Z2790⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z3996 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1351,(R (R Z4758 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u108 Z2198 108),Z6829,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),Z7383,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z763,Z4154,Z763,Z763⟩,⟨Z1514,(R (R Z4847 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2375,Z6953,Z2375,Z2375⟩,⟨(R u64 Z3277 64),Z7564,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4432,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,Z5360,Z1759,Z1759⟩,⟨(R u116 Z2630 116),Z7116,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z298,Z3813,Z298,Z298⟩,⟨(R Z1170 u21 21),(R Z4634 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1973 37),Z6742,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2827 u56 56),(R (R Z7239 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z675,(R (R (R Z4024 u8 8) u48 48) u72 72),Z675,Z675⟩,⟨(R u27 Z1395 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z6881,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),Z7428,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4204,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1537,Z1537⟩,⟨Z2414,Z6979,Z2414,Z2414⟩,⟨Z3351,(R (R Z7592 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1019 116),Z4490,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1822,(R Z5493 u48 48),Z1822,Z1822⟩,⟨(R u116 Z2687 116),Z7161,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨(R u57 Z2070 57),Z6764,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2857,(R (R Z7284 u10 10) u74 74),Z2857,Z2857⟩⟩,⟨⟨Z711,Z4058,Z711,Z711⟩,⟨(R u91 Z1427 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,(R (R Z6905 u10 10) u74 74),Z2276,Z2276⟩,⟨Z3178,(R (R Z7489 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R Z827 u72 72),Z4258,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1564 27),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7024,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3401,Z7643,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z4534,Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R Z5736 u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),(R (R Z7190 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3888,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z4728,Z1238,Z1238⟩,⟨(R u108 Z2144 108),Z6803,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7327 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z734,(R Z4106 u56 56),Z734,Z734⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R (R Z4822 u8 8) u56 56) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2322 101),Z6930,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u64 Z3215 64),Z7519,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z905,Z4308,Z905,Z905⟩,⟨Z1606,Z5096,Z1606,Z1606⟩,⟨(R Z2563 u52 52),(R (R Z7051 u10 10) u74 74),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3469,Z7695,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,Z7789,(R u65 Z19 65)⟩,⟨Z936,Z4388,Z936,Z936⟩,⟨(R Z1658 u128 128),(R Z5188 u56 56),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2594,(R (R Z7096 u21 21) u85 85),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3776,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1143 u85 85),Z4592,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1939 101),Z6719,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2798,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),Z2798,Z2798⟩⟩,⟨⟨Z631,(R (R Z4004 u8 8) u72 72),Z631,Z631⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z4762 u8 8) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u108 Z2205 108),Z6839,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2981 121),Z7399,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4166,Z770,Z770⟩,⟨Z1519,(R (R Z4856 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2379,(R (R Z6959 u21 21) u85 85),Z2379,Z2379⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),(R (R Z7572 u21 21) u85 85),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z995,Z4448,Z995,Z995⟩,⟨Z1763,(R Z5400 u48 48),Z1763,Z1763⟩,⟨(R u116 Z2675 116),Z7126,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3818,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1181,Z4646,Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R (R Z6748 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2837,(R (R Z7248 u10 10) u74 74),Z2837,Z2837⟩⟩,⟨⟨Z685,(R (R Z4032 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1399 27),(R (R Z4787 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),Z7435,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,Z4218,Z806,Z806⟩,⟨Z1541,(R (R Z4877 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2424,Z6986,Z2424,Z2424⟩,⟨Z3372,(R (R Z7600 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z4506,Z1027,Z1027⟩,⟨(R u116 Z1847 116),(R Z5538 u56 56),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2692 116),(R (R Z7174 u10 10) u74 74),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3861,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1212,(R Z4696 u56 56),Z1212,Z1212⟩,⟨(R u121 Z2093 121),Z6768,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2892 116),Z7295,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z718 u74 74),Z4068,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1450,(R (R Z4807 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u37 Z2285 37),(R (R Z6911 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,(R (R Z7495 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4272,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1572 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z7034,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3433,Z7650,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3716,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1112,Z4548,Z1112,Z1112⟩,⟨(R u101 Z1891 101),(R Z5773 u48 48),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z570,(R (R Z3976 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1248 u72 72),(R (R Z4737 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2155 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),Z7334,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z747,Z4118,Z747,Z747⟩,⟨Z1502,(R (R Z4826 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2336,Z6935,Z2336,Z2336⟩,⟨(R Z3237 u59 59),Z7526,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z911,Z4320,Z911,Z911⟩,⟨(R u64 Z1622 64),Z5113,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u116 Z2568 116),Z7063,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3475,Z7703,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7840,(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4404,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5213,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7102 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3784,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1147,Z4604,Z1147,Z1147⟩,⟨(R u40 (R u37 Z1959 37) 40),Z6726,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2802,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z665,(R (R Z4010 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1379 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),Z6850,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7411 u21 21) u85 85),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z774,Z4186,Z774,Z774⟩,⟨Z1528,(R (R (R Z4861 u8 8) u48 48) u72 72),Z1528,Z1528⟩,⟨Z2395,(R (R Z6965 u21 21) u85 85),Z2395,Z2395⟩,⟨Z3321,(R (R Z7578 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,Z4460,Z1006,Z1006⟩,⟨Z1788,Z5415,Z1788,Z1788⟩,⟨(R u116 Z2679 116),Z7134,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3824,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1193,(R (R Z4657 u48 48) u56 56),Z1193,Z1193⟩,⟨(R Z2009 u104 104),(R (R Z6752 u10 10) u74 74),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2847,(R (R Z7255 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4040 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1403 27),(R (R (R Z4792 u8 8) u48 48) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),Z6895,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),Z7451,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z813,Z4230,Z813,Z813⟩,⟨Z1545,(R (R (R (R Z4885 u8 8) u48 48) u56 56) u72 72),Z1545,Z1545⟩,⟨Z2431,Z6996,Z2431,Z2431⟩,⟨Z3378,(R (R Z7620 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1031 116),Z4516,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1854 116),(R (R Z5634 u48 48) u56 56),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2696 116),(R (R Z7178 u10 10) u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3866,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4706,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),Z6779,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2917 57),Z7311,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4084,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1470 u25 25),(R (R Z4812 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2304 101),Z6918,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3204,Z7502,Z3204,Z3204⟩⟩,⟨⟨Z883,Z4290,Z883,Z883⟩,⟨(R u91 Z1586 91),(R Z5066 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2547,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z2547,Z2547⟩,⟨Z3441,Z7658,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3722,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1116 u21 21),Z4560,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z1895 101),(R (R Z5819 u48 48) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2760,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z2760,Z2760⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3984 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1252 u72 72),(R (R Z4749 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2170,(R (R Z6815 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2953 57),Z7347,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z753,Z4126,Z753,Z753⟩,⟨Z1506,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1506,Z1506⟩,⟨(R (R Z2353 u38 38) u48 48),Z6941,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7534,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z922,Z4332,Z922,Z922⟩,⟨Z1627,Z5132,Z1627,Z1627⟩,⟨Z2574,Z7073,Z2574,Z2574⟩,⟨Z3495,Z7738,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3514,Z7760,(R u1 Z6 1)⟩,⟨Z929,Z4358,Z929,Z929⟩,⟨Z1644,Z5163,Z1644,Z1644⟩,⟨(R u116 Z2582 116),Z7085,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3749,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1136,(R Z4573 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1901 101),(R Z5870 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7209 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z3990 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4755 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6824,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2974 121),Z7364,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z759,Z4146,Z759,Z759⟩,⟨Z1511,(R (R Z4843 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2368,Z6948,Z2368,Z2368⟩,⟨(R u64 Z3265 64),Z7555,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4416,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1734 u38 38),Z5318,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2624 116),Z7112,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3792,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1167,Z4620,Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z6736,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2819,(R (R Z7235 u10 10) u74 74),Z2819,Z2819⟩⟩,⟨⟨Z671,(R (R Z4020 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1390 91),(R (R (R Z4777 u8 8) u48 48) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),Z6871,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3111 57),(R (R Z7420 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z780,Z4198,Z780,Z780⟩,⟨Z1534,(R (R Z4867 u8 8) u72 72),Z1534,Z1534⟩,⟨(R Z2406 u48 48),Z6973,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3337,(R (R Z7586 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1015 u52 52),Z4478,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1817,Z5478,Z1817,Z1817⟩,⟨(R u116 Z2684 116),Z7143,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3839,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1198 u85 85),(R Z4672 u48 48),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48) u56 56),(R (R Z6759 u10 10) u74 74),(R (R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48) u56 56),(R (R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48) u56 56)⟩,⟨Z2854,(R (R Z7278 u10 10) u74 74),Z2854,Z2854⟩⟩,⟨⟨Z705,Z4050,Z705,Z705⟩,⟨(R u91 Z1424 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),(R (R Z6902 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 Z3172 64),Z7477,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z824 u72 72),Z4246,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z7006,Z2465,Z2465⟩,⟨Z3386,Z7633,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R Z4528 u48 48),Z1095,Z1095⟩,⟨(R u37 Z1879 37),(R Z5710 u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),(R (R Z7186 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R Z4717 u56 56),Z1232,Z1232⟩,⟨(R Z2138 u44 44),Z6797,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z729,Z4098,Z729,Z729⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R Z4819 u8 8) u48 48) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2316 101),Z6926,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3209,Z7510,Z3209,Z3209⟩⟩,⟨⟨Z896,(R Z4300 u56 56),Z896,Z896⟩,⟨(R u91 Z1597 91),Z5092,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R (R Z7047 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3462,Z7680,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,Z7784,(R u1 Z11 1)⟩,⟨Z933,Z4372,Z933,Z933⟩,⟨(R Z1655 u128 128),(R Z5175 u48 48),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2586,Z7092,Z2586,Z2586⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3757,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z4584,Z1140,Z1140⟩,⟨(R u101 Z1936 101),Z6715,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2792,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),Z2792,Z2792⟩⟩,⟨⟨Z618,(R (R Z3998 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z4759 u8 8) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2200 108),Z6830,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2978 121),Z7386,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z764,Z4158,Z764,Z764⟩,⟨Z1515,(R (R Z4849 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2376,Z6954,Z2376,Z2376⟩,⟨(R u64 (R (R Z3285 u48 48) u56 56) 64),(R (R Z7567 u21 21) u85 85),(R u64 (R (R Z3285 u48 48) u56 56) 64),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4436,Z985,Z985⟩,⟨Z1760,(R Z5386 u56 56),Z1760,Z1760⟩,⟨Z2639,Z7118,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨Z1173,(R Z4636 u56 56),Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z6743,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2829 u56 56),(R (R Z7242 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z679,(R (R Z4026 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1396 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),(R (R Z6884 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),Z7429,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4206,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1538,(R (R Z4873 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2416,Z6980,Z2416,Z2416⟩,⟨Z3352,(R (R Z7594 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3642,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u116 Z1022 116),Z4494,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u40 Z1825 40),(R Z5504 u56 56),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2688 116),Z7164,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1202,Z4688,Z1202,Z1202⟩,⟨(R u57 Z2074 57),Z6765,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2858,(R (R Z7285 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨Z712,Z4062,Z712,Z712⟩,⟨(R u91 Z1428 91),(R (R Z4804 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),(R (R Z6906 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3183,(R (R Z7490 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R Z828 u72 72),Z4260,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z7025,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3403,Z7646,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,Z4536,Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5748 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7191 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3890,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,Z4730,Z1240,Z1240⟩,⟨(R u108 Z2145 108),Z6804,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2946,(R (R Z7329 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z739,(R Z4108 u56 56),Z739,Z739⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4823 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2325,Z6932,Z2325,Z2325⟩,⟨(R u64 Z3219 64),Z7520,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z906,Z4310,Z906,Z906⟩,⟨(R u64 Z1616 64),Z5103,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2564 u52 52),Z7054,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3470,Z7699,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7794,(R u65 Z20 65)⟩,⟨(R u27 Z938 27),(R Z4396 u48 48),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5189 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2606,(R (R Z7097 u21 21) u85 85),Z2606,Z2606⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3778,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u85 85),(R Z4596 u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1940 101),Z6721,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2799,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z2799,Z2799⟩⟩,⟨⟨Z640,(R (R Z4006 u8 8) u72 72),Z640,Z640⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z4763 u8 8) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2209,Z6842,Z2209,Z2209⟩,⟨(R u121 Z2982 121),Z7405,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z771,Z4170,Z771,Z771⟩,⟨Z1520,(R (R Z4857 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2380,(R (R Z6960 u21 21) u85 85),Z2380,Z2380⟩,⟨(R u64 (R (R Z3290 u48 48) u56 56) 64),(R (R Z7573 u21 21) u85 85),(R u64 (R (R Z3290 u48 48) u56 56) 64),(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,Z4452,Z1000,Z1000⟩,⟨Z1765,(R Z5401 u48 48),Z1765,Z1765⟩,⟨(R u116 Z2676 116),Z7128,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3820,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1182,Z4648,Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R (R Z6749 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2839,(R (R Z7251 u10 10) u74 74),Z2839,Z2839⟩⟩,⟨⟨Z686,(R (R (R Z4034 u8 8) u56 56) u72 72),Z686,Z686⟩,⟨(R u27 Z1400 27),(R (R Z4788 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),Z6889,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z7442,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,Z4220,Z807,Z807⟩,⟨Z1542,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1542,Z1542⟩,⟨Z2427,Z6989,Z2427,Z2427⟩,⟨Z3373,(R (R Z7602 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1028 116),Z4508,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1848,(R Z5601 u48 48),Z1848,Z1848⟩,⟨(R u116 Z2693 116),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3862,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),Z4700,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2096 121),Z6769,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2898 116),Z7297,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z719 u74 74),Z4074,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1457,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1457,Z1457⟩,⟨(R u37 Z2287 37),(R (R Z6912 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3201,(R (R Z7496 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z859 65),Z4276,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3434,Z7654,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1113,Z4550,Z1113,Z1113⟩,⟨(R u101 Z1892 101),(R Z5785 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),(R (R Z7197 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z582,(R (R Z3978 u8 8) u72 72),Z582,Z582⟩,⟨Z1249,(R (R Z4741 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2157 108),(R (R Z6809 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2950 57),Z7337,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z749,Z4120,Z749,Z749⟩,⟨Z1503,(R (R Z4827 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2348,Z6936,Z2348,Z2348⟩,⟨Z3251,Z7528,Z3251,Z3251⟩⟩,⟨⟨Z914,Z4324,Z914,Z914⟩,⟨(R u64 Z1624 64),Z5114,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u116 Z2570 116),Z7068,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3477,Z7721,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,Z7846,(R u65 Z24 65)⟩,⟨(R u91 Z964 91),(R Z4406 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5264 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7104 u21 21) u85 85),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3786,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1148,(R Z4608 u56 56),Z1148,Z1148⟩,⟨(R u40 (R u37 Z1960 37) 40),Z6729,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2803,(R (R Z7228 u10 10) u74 74),Z2803,Z2803⟩⟩,⟨⟨Z666,(R (R Z4012 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1380 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z6851,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 Z3093 116),(R (R Z7413 u21 21) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z775,Z4190,Z775,Z775⟩,⟨Z1529,(R (R Z4862 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2398,(R (R Z6966 u21 21) u85 85),Z2398,Z2398⟩,⟨Z3322,(R (R Z7579 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1011 u52 52),Z4466,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1812,Z5445,Z1812,Z1812⟩,⟨(R u116 Z2680 116),Z7135,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3825,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1194,(R (R Z4658 u48 48) u56 56),Z1194,Z1194⟩,⟨(R (R (R u40 (R Z2032 u38 38) 40) u48 48) u56 56),(R (R Z6753 u10 10) u74 74),(R (R (R u40 (R Z2032 u38 38) 40) u48 48) u56 56),(R (R (R u40 (R Z2032 u38 38) 40) u48 48) u56 56)⟩,⟨Z2849,(R (R Z7259 u10 10) u74 74),Z2849,Z2849⟩⟩,⟨⟨Z695,(R (R Z4042 u8 8) u72 72),Z695,Z695⟩,⟨(R u27 Z1404 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z6896,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,Z7455,Z3155,Z3155⟩⟩,⟨⟨Z815,Z4232,Z815,Z815⟩,⟨Z1546,(R (R (R Z4886 u8 8) u48 48) u72 72),Z1546,Z1546⟩,⟨Z2432,Z6998,Z2432,Z2432⟩,⟨Z3380,(R (R Z7621 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1033 116),Z4518,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5649 u56 56),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2697 116),(R (R Z7179 u10 10) u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3867,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4708,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2112,(R (R Z6793 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u57 Z2926 57),Z7314,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4086,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R Z4813 u8 8) u72 72),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u101 Z2307 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3205 u128 128),Z7503,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z884,Z4292,Z884,Z884⟩,⟨(R u91 Z1590 91),(R Z5069 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,(R (R Z7041 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3443,Z7673,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z175,Z3724,Z175,Z175⟩,⟨Z1132,(R Z4564 u48 48),Z1132,Z1132⟩,⟨(R u101 Z1896 101),(R (R Z5847 u48 48) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2762,(R (R Z7203 u10 10) u74 74),Z2762,Z2762⟩⟩,⟨⟨Z596,(R (R Z3985 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1253 u72 72),(R (R Z4751 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2181,(R (R Z6816 u21 21) u85 85),Z2181,Z2181⟩,⟨(R u57 Z2954 57),Z7353,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,Z4134,Z754,Z754⟩,⟨Z1507,(R (R Z4836 u8 8) u72 72),Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6943,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7536,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z923,Z4340,Z923,Z923⟩,⟨Z1634,(R Z5150 u48 48),Z1634,Z1634⟩,⟨(R u116 Z2578 116),Z7080,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3508,Z7739,Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36571 ok36571)
