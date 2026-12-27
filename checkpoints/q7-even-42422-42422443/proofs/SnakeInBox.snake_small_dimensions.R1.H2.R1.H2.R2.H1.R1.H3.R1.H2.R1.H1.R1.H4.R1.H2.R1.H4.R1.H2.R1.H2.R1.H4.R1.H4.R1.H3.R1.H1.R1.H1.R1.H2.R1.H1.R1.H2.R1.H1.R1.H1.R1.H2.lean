import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 98967723868206) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 8781713106670514438158) (lf 44535120453701) (lf 44535120453701)) (lf 8389501029)) (node (node (lf 110512261111941) (lf 3375481) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458762415) (lf 8412553052910864777244) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 1540156) (lf 14966972559) (lf 14966972559)) (lf 8389566549)) (node (node (lf 7822230218758660702340) (lf 878296495806578716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 8117288043145546956808) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 130852622024736) (lf 14430052505) (lf 14430052505)) (lf 9445872513900345000124)) (node (node (lf 990895282853224588) (lf 125357412614240) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1581121) (lf 87970325725196) (lf 1581121) (lf 1581121)) (node (lf 1144036915261587614) (lf 129755660517446) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3260753) (lf 1597579) (lf 1597579)) (node (lf 101166882300040) (lf 138550545711156) (lf 101166882300040) (lf 101166882300040)) (node (lf 745551) (lf 8117288049742616723476) (lf 745551) (lf 745551)) (lf 8523735147)) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 9298275991627431346204) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 140750776959046) (lf 5839151123) (lf 5839151123)) (lf 206716776947828)) (node (node (lf 14429642887) (lf 878304193461829676) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 7674737322161552801800) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255168603) (lf 8707854091473201627184) (lf 8255168603) (lf 8255168603)) (lf 140203773386943)) (node (node (lf 122606218043535) (lf 138548666662936) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744801) (lf 120955675049996) (lf 141300197744801) (lf 141300197744801)) (node (lf 13060772241828668530754) (lf 129757136912476) (lf 13060772241828668530754) (lf 13060772241828668530754)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3244381) (lf 9463472261) (lf 9463472261)) (node (lf 4094042157) (lf 125357748158536) (lf 4094042157) (lf 4094042157)) (node (lf 1794187) (lf 8781541973183208931348) (lf 1794187) (lf 1794187)) (lf 9372022478413690945710)) (node (node (lf 7600842271574514024582) (lf 13087703092) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716799950966136852) (lf 9298276011418640646208) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12544308434414017740820) (lf 1933420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980598971)) (node (node (lf 101715094446217) (lf 1135006071473012788) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021021) (lf 8781650052977196253192) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556701) (lf 140750105870396) (lf 68725718556701) (lf 68725718556701)) (lf 70926889590881)) (node (node (lf 10625756967207516225564) (lf 139648446742556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 565315) (lf 103363622961166) (lf 565315) (lf 565315)) (lf 129757741859012) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961356) (lf 138555109113976) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449747535) (lf 107762877497376) (lf 7449747535) (lf 7449747535)) (lf 1007715)) (node (node (lf 83417800140907063963435012) (lf 16644137080) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 7305577260705321746440) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 8781496943784004911136) (lf 1761367) (lf 1761367)) (lf 141304224768189)) (node (node (lf 51129237020685) (lf 109964249792584) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523358271) (lf 8781316788803793485836) (lf 8523358271) (lf 8523358271)) (node (lf 53332690034775) (lf 129755526299716) (lf 53332690034775) (lf 53332690034775)) (lf 141304291885248)) (node (node (lf 6778429485) (lf 116559507521576) (lf 6778429485) (lf 6778429485)) (node (lf 8412634141899923931268) (lf 8781496933888400261134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449976939) (lf 3424567)))) (node (node (node (node (lf 1161964988953313284) (lf 3162439) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 3288670247) (lf 11677728814) (lf 3288670247) (lf 3288670247)) (node (lf 1477224663142154248) (lf 103364025614356) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 13429788191944845590572)) (node (node (lf 900812293645844612) (lf 3473785) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 8412670146501176623132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513262256791076936) (lf 114362363281476) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852433461)) (node (node (lf 2080579607) (lf 954870333855924252) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 7674638242969750470664) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 103365904662576) (lf 16711852185) (lf 16711852185)) (lf 2089087)) (node (node (lf 18144022421519) (lf 138551552344160) (lf 18144022421519) (lf 18144022421519)) (node (lf 70922862567473) (lf 8707655913298387664908) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010329681) (lf 9445804931310846591046) (lf 70925010329681) (lf 70925010329681)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 163834346553388) (lf 125356808634426) (lf 163834346553388) (lf 163834346553388)) (node (lf 1695949) (lf 7231916391796985692180) (lf 1695949) (lf 1695949)) (lf 8523735087)) (node (node (lf 7527046286980775231620) (lf 13087473688) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 8412580075608140677150) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 129756331606096) (lf 14295916691) (lf 14295916691)) (lf 17249018101)) (node (node (lf 18143619768329) (lf 1116999921515298860) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723570860085) (lf 8707754990291166740488) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846135515) (lf 129754184122416) (lf 16846135515) (lf 16846135515)) (lf 1153061708313116862)) (node (node (lf 999903581619609742) (lf 94568469331996) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 141300197728433) (lf 129751768203276) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504007331) (lf 129757271130206) (lf 15504007331) (lf 15504007331)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 4094009357) (lf 125358553464916) (lf 4094009357) (lf 4094009357)) (node (lf 14832771277) (lf 8191345242015231868948) (lf 14832771277) (lf 14832771277)) (lf 8657952849)) (node (node (lf 1234031379352813587) (lf 13087801408) (lf 1234031379352813587) (lf 1234031379352813587)) (node (lf 134153036562613) (lf 6493884492663606050824) (lf 134153036562613) (lf 134153036562613)) (node (lf 14295916693) (lf 140753327095916) (lf 14295916693) (lf 14295916693)) (lf 16846119099)) (node (node (lf 10805780617) (lf 963872584167505978) (lf 10805780617) (lf 10805780617)) (node (lf 106115557073053) (lf 9445804897225986129928) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839492372788973043740) (lf 108864805060676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889394241)) (node (node (lf 106113677910169) (lf 105563719991326) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 1163278) (lf 1630403) (lf 1630403)) (lf 1892455) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 7449485359) (lf 7895918118056491204636) (lf 7449485359) (lf 7449485359)) (node (lf 5302181903) (lf 129753110380576) (lf 5302181903) (lf 5302181903)) (lf 2007267)) (node (node (lf 86321931657363) (lf 17047249022) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 81372987424776) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 8707745996286051516448) (lf 14967038163) (lf 14967038163)) (lf 141304224719085)) (node (node (lf 103914654638229) (lf 1144024265844047944) (lf 103914654638229) (lf 103914654638229)) (node (lf 4228243487) (lf 107761535320076) (lf 4228243487) (lf 4228243487)) (node (lf 52232909938719) (lf 8191291226307494019142) (lf 52232909938719) (lf 52232909938719)) (lf 3195139)) (node (node (lf 1315106070263595012) (lf 138549740404776) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 47833655336967) (lf 108861181181966) (lf 47833655336967) (lf 47833655336967)) (lf 909419) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 3825541129) (lf 139649654702126) (lf 3825541129) (lf 3825541129)) (node (lf 14027399367) (lf 122055723565076) (lf 14027399367) (lf 14027399367)) (lf 1135037413930598604)) (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 9298122869240100470812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027440332) (lf 129755526299716) (lf 14027440332) (lf 14027440332)) (lf 16712114357)) (node (node (lf 84023517438318590189256710) (lf 1144021518205829148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414197357364871227) (lf 103363220307976) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1117010369560772760) (lf 107763951239216) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 14093889002892771967038)) (node (node (lf 52231030448159) (lf 1135043454868357240) (lf 52231030448159) (lf 52231030448159)) (node (lf 96718788228421268288241696) (lf 107761535320076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555735073) (lf 122059750096976) (lf 53332555735073) (lf 53332555735073)) (lf 3260687))) (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (node (lf 3288702989) (lf 139650460008506) (lf 3288702989) (lf 3288702989)) (node (lf 1679499) (lf 8117414150532183326740) (lf 1679499) (lf 1679499)) (lf 140203773485231)) (node (node (lf 1216014783430647814) (lf 10604339230) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 864788446912544936) (lf 9371846803936382615596) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8043744303020015894674) (lf 1802332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056315)) (node (node (lf 84122774184073) (lf 900818890849321012) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 8707800026287440527368) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 8781532987974186729532) (lf 1810525) (lf 1810525)) (lf 8658083965)) (node (node (lf 53328528793629) (lf 109961632350236) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695649) (lf 81373390077966) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806341) (lf 9445804944504986124382) (lf 6778806341) (lf 6778806341)) (lf 3211553))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 8707863083279293595668) (lf 15906480325) (lf 15906480325)) (lf 8657936433)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 516153) (lf 8707493781512778776584) (lf 516153) (lf 516153)) (node (lf 14832803989) (lf 7674638256163890004000) (lf 14832803989) (lf 14832803989)) (lf 70926889492573)) (node (node (lf 1286173) (lf 963875882702389312) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 8190993956846249820172) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053717661) (lf 114362363281476) (lf 139103053717661) (lf 139103053717661)) (lf 8657838145)) (node (node (lf 864779649745649816) (lf 136350046027806) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 55531042054213) (lf 8117288046444081840142) (lf 55531042054213) (lf 55531042054213)) (lf 131407143526599) (lf 3440943))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 9371657643955939688476) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 114361021104176) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 86321931657349) (lf 837753102903230488) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 120955406614536) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 114359947362336) (lf 14430036119) (lf 14430036119)) (lf 141304224653501)) (node (node (lf 121508719763613) (lf 1135023663659057236) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575583) (lf 1146892) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664121374) (lf 8191345269503022563398) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795)) (node (node (lf 6912548903) (lf 105564659515436) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 8781641049076476379150) (lf 127008023060679) (lf 127008023060679)) (lf 15906726115) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 101166882300070) (lf 12080382004) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912455598217) (lf 140747421515796) (lf 114912455598217) (lf 114912455598217)) (lf 9298226494919463764140)) (node (node (lf 147337511018500) (lf 3441021) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622121) (lf 1134992876326617116) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 122059079008326) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 10671546515) (lf 86870747512862) (lf 10671546515) (lf 10671546515)) (node (lf 16778756283) (lf 8117450172732132589576) (lf 16778756283) (lf 16778756283)) (node (lf 6376104027) (lf 8191291214212866113584) (lf 6376104027) (lf 6376104027)) (lf 141304358887647)) (node (node (lf 122606352326807) (lf 98966247473176) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691421873) (lf 8117504218126684389388) (lf 106115691421873) (lf 106115691421873)) (node (lf 12987084341976450695200) (lf 140751448047696) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391763))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 892973) (lf 136352327729216) (lf 892973) (lf 892973)) (node (lf 1695883) (lf 8707745989688981749780) (lf 1695883) (lf 1695883)) (lf 1144045712696983726)) (node (node (lf 783713206178758790) (lf 11543863340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995944616) (lf 8412616113201252728878) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327672045637) (lf 1818718) (lf 64327672045637) (lf 64327672045637)) (lf 8255135803)) (node (node (lf 10268893321) (lf 98962489499700) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187765) (lf 8707854069482969071624) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605853) (lf 120958896275516) (lf 68725718605853) (lf 68725718605853)) (lf 8658083937)) (node (node (lf 53330676293661) (lf 125354795368476) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545760) (lf 81373390077966) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 130307497681093) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (node (lf 103365905588364) (lf 136354743648356) (lf 103365905588364) (lf 103365905588364)) (node (lf 15906480269) (lf 8781713109969049321492) (lf 15906480269) (lf 15906480269)) (lf 1657385143260282928)) (node (node (lf 46732801122323) (lf 1597536) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515687) (lf 8781289765007005958152) (lf 1515687) (lf 1515687)) (node (lf 134705007206597) (lf 8781442900588476366880) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672658419804)) (node (node (lf 33537319477261) (lf 1116998270033264704) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808193998979228) (lf 5903624713299868942348) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1135028616763637916) (lf 8707854102468317904964) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 141304224751809)) (node (node (lf 15167963299) (lf 98967321215016) (lf 15167963299) (lf 15167963299)) (node (lf 11953940565910645915652) (lf 96766553096206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 127008761233574) (lf 3391797))) (node (node (node (lf 9740205152082650513412) (lf 3391859) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122137102) (lf 9297933718055750565916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972615) (lf 129754184122416) (lf 14966972615) (lf 14966972615)) (lf 8121131109)) (node (node (lf 117110136348821) (lf 107212585041944) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 130851011411976) (lf 8120639513) (lf 8120639513)) (node (lf 14430150857) (lf 122056528871456) (lf 14430150857) (lf 14430150857)) (lf 139104664395965)) (node (node (lf 121508719730829) (lf 1135024763170685014) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 6936696424625011425292) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530088654) (lf 122059079008326) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211529)) (node (node (lf 11342766215) (lf 11543511084) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 9445732842930482954254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1126030764565946594) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 102266258800686) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 9445804900524521013262) (lf 40136939708425) (lf 40136939708425)) (lf 7315693613)) (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 9150422815860589019164) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 129754989428796) (lf 16040714383) (lf 16040714383)) (lf 8389566517)) (node (node (lf 7822230220957683957892) (lf 878300893853155356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526441) (lf 8191075019440519381000) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 140748226822176) (lf 16711868569) (lf 16711868569)) (lf 9445872513899808129212)) (node (node (lf 990895282651824268) (lf 136348770959456) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356260897) (lf 7674638245168773726220) (lf 35738356260897) (lf 35738356260897)) (node (lf 53332690051153) (lf 130855172161606) (lf 53332690051153) (lf 53332690051153)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 3959808045) (lf 139650057355316) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 87970862596116) (lf 876623) (lf 876623)) (lf 7449960495)) (node (node (lf 918820095354028164) (lf 3441023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477609) (lf 9372080982320913285148) (lf 4362477609) (lf 4362477609)) (node (lf 6107586579) (lf 120960238452816) (lf 6107586579) (lf 6107586579)) (lf 1693423836756607032)) (node (node (lf 7895918115861830975622) (lf 94564442988588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 8117459179931387346952) (lf 68723839311931) (lf 68723839311931)) (node (lf 12765696389844770185298) (lf 8781641067768174051376) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1153061709118554334)) (node (node (lf 855771900802154638) (lf 139648178307096) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557171377) (lf 8707854071681992327180) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 130856648556636) (lf 15504023779) (lf 15504023779)) (lf 3326229))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 3288702989) (lf 126457259802696) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 114359142055956) (lf 1925259) (lf 1925259)) (lf 8657952877)) (node (node (lf 1204243) (lf 12483387450) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 9150611991234194735176) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 1949806) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17114816747)) (node (node (lf 10268876937) (lf 1144013270727770164) (lf 10268876937) (lf 10268876937)) (node (lf 106115557138605) (lf 129751499767816) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839492374438441861204) (lf 7674737355146901635140) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590849)) (node (node (lf 10625756967207516225560) (lf 92369580261406) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 581699) (lf 107761669537806) (lf 581699) (lf 581699)) (lf 134155788370116) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025420) (lf 139654620758136) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465167) (lf 114359947362336) (lf 5436465167) (lf 5436465167)) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 16644595832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465954029718) (lf 7674512142180183867400) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232641372183) (lf 7305793446681575456800) (lf 52232641372183) (lf 52232641372183)) (lf 139105067180253)) (node (node (lf 51131384569877) (lf 1026930675532202056) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341807) (lf 87970325725196) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701911) (lf 130855037943876) (lf 69825498701911) (lf 69825498701911)) (lf 141304291852480)) (node (node (lf 1315079681447624708) (lf 11275075624) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 8412670170696942895236) (lf 107761669537806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8255283307) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 126455514972206) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614661) (lf 108861583835156) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639781)) (node (node (lf 7379454317793297612932) (lf 3506553) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 9150539909450900865052) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912791199944) (lf 120959433146436) (lf 114912791199944) (lf 114912791199944)) (lf 16980582645)) (node (node (lf 5838675991) (lf 107212853477404) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 8117360100739585015816) (lf 16711622825) (lf 16711622825)) (node (lf 16711753881) (lf 8707709976285125509168) (lf 16711753881) (lf 16711753881)) (lf 70927023726687)) (node (node (lf 52229017165847) (lf 139647305891936) (lf 52229017165847) (lf 52229017165847)) (node (lf 70922862567457) (lf 7231970430594467725324) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332689952801) (lf 8191345275000580702288) (lf 53332689952801) (lf 53332689952801)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 163834346553390) (lf 126456320278586) (lf 163834346553390) (lf 163834346553390)) (node (lf 1679555) (lf 7305703368091958116372) (lf 1679555) (lf 1679555)) (lf 69826438291503)) (node (node (lf 1171471) (lf 10470121500) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 774711501327269928) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 130855843250256) (lf 14698602707) (lf 14698602707)) (lf 16712114361)) (node (node (lf 18143619751945) (lf 1144021519279570988) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860077) (lf 8117504215927661133832) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070931) (lf 130853695766576) (lf 14967070931) (lf 14967070931)) (lf 1148555359906676926)) (node (node (lf 999903581552427150) (lf 98966515908636) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197728417) (lf 130851279847436) (lf 141300197728417) (lf 141300197728417)) (node (lf 15772442787) (lf 130856782774366) (lf 15772442787) (lf 15772442787)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (node (lf 15906513101) (lf 120956211920916) (lf 15906513101) (lf 15906513101)) (lf 8657952817)) (node (node (lf 10134659219) (lf 13422911560) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925844) (lf 7674476113383164837896) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785989) (lf 140753461313646) (lf 121510330785989) (lf 121510330785989)) (lf 9372081034554964132026)) (node (node (lf 12416458905) (lf 1144021520219095098) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472877) (lf 5460875833932270125068) (lf 139101174472877) (lf 139101174472877)) (node (lf 12839492374438441811996) (lf 8781541999571487998020) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658034785)) (node (node (lf 106113677893785) (lf 117658348077086) (lf 106113677893785) (lf 106113677893785)) (node (lf 1728707) (lf 129751902421006) (lf 1728707) (lf 1728707)) (lf 61029808365639) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 711654509474201628) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 130852622024736) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 8707529810309797806088) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 108862389141536) (lf 14430134471) (lf 14430134471)) (lf 141304224719069)) (node (node (lf 121506840682645) (lf 116557561462868) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341871) (lf 114358605185036) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 114362497499206) (lf 69825364418591) (lf 69825364418591)) (lf 3252619)) (node (node (lf 10773348927599370633220) (lf 139649252048936) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 98530627489893313900199942) (lf 114358739402766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 876643) (lf 3195197)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 102266661453876) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614601) (lf 1212436) (lf 114912455614601) (lf 114912455614601)) (lf 1135037413930598572)) (node (node (lf 1171595) (lf 3375485) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 9371909845535072895004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027440328) (lf 130855037943876) (lf 14027440328) (lf 14027440328)) (lf 16980549861)) (node (node (lf 10268893331) (lf 878296495940796446) (lf 10268893331) (lf 10268893331)) (node (lf 12752224443) (lf 8781496930589865377800) (lf 12752224443) (lf 12752224443)) (node (lf 136353804779672) (lf 8191246178216592326704) (lf 136353804779672) (lf 136353804779672)) (lf 141304358985967)) (node (node (lf 52228882882575) (lf 1135043458626453624) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788228421268288176160) (lf 7674737324360576057356) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010313249) (lf 8781650092559614853200) (lf 70925010313249) (lf 70925010313249)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (node (lf 1695939) (lf 103364025614356) (lf 1695939) (lf 1695939)) (lf 140203773452463)) (node (node (lf 1216014783430770703) (lf 13087522846) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318457409704) (lf 954857685445673004) (lf 97318457409704) (lf 97318457409704)) (node (lf 1744981) (lf 129757136912476) (lf 1744981) (lf 1744981)) (lf 8523849851)) (node (node (lf 10268893333) (lf 954862086377865268) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 8781587002582412951560) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817045) (lf 108864268189756) (lf 53332555817045) (lf 53332555817045)) (lf 70927023841345)) (node (node (lf 53328528793625) (lf 116558702215196) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 6493920524759159963662) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852630117) (lf 130857722298476) (lf 7852630117) (lf 7852630117)) (lf 3277089))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 130304812916909) (lf 16643981408) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 129752305074196) (lf 13758931085) (lf 13758931085)) (lf 7315529777)) (node (node (lf 15944596496403) (lf 14362894422) (lf 15944596496403) (lf 15944596496403)) (node (lf 516135) (lf 8781280757807751200776) (lf 516135) (lf 516135)) (node (lf 16443416773) (lf 8117360113933724549152) (lf 16443416773) (lf 16443416773)) (lf 70926889492541)) (node (node (lf 18143888187405) (lf 105562445185088) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971869) (lf 78074720927756) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135028616763703500) (lf 8707800059272789360708) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304359002361)) (node (node (lf 105563922088092) (lf 138549069316126) (lf 105563922088092) (lf 105563922088092)) (node (lf 11953940565910847266882) (lf 87970459942926) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243471) (lf 9297915703657241051164) (lf 4228243471) (lf 4228243471)) (node (lf 14966989007) (lf 120958090969136) (lf 14966989007) (lf 14966989007)) (lf 137455329886418)) (node (node (lf 99516339658901) (lf 864774700667502616) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 122054918258696) (lf 8120705081) (lf 8120705081)) (node (lf 122609976631495) (lf 120957017227296) (lf 122609976631495) (lf 122609976631495)) (lf 141304224522429)) (node (node (lf 103914386137229) (lf 117657073090646) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 129751768203276) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424395685918) (lf 120959567364166) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3547567)) (node (node (lf 6912598055) (lf 109962706092076) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 122055320911886) (lf 127007083520135) (lf 127007083520135)) (lf 16846266603) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 96768366002312) (lf 125356405981236) (lf 96768366002312) (lf 96768366002312)) (node (lf 13490495625) (lf 6936696429023057936404) (lf 13490495625) (lf 13490495625)) (lf 1135037413527748780)) (node (node (lf 147337511141389) (lf 3539325) (lf 147337511141389) (lf 147337511141389)) (node (lf 3288719401) (lf 1144000075715575836) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 1622086) (lf 6107603027) (lf 6107603027)) (lf 16443547829)) (node (node (lf 14429642899) (lf 1144001176099864606) (lf 14429642899) (lf 14429642899)) (node (lf 16778772667) (lf 107761266884616) (lf 16778772667) (lf 16778772667)) (node (lf 6241869907) (lf 114361021104176) (lf 6241869907) (lf 6241869907)) (lf 141304358887615)) (node (node (lf 105014166282383) (lf 109961363914776) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 8191291194421656813580) (lf 106115691421857) (lf 106115691421857)) (node (lf 12987084341976450596896) (lf 122060555403356) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522835))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 4094009357) (lf 138551351017536) (lf 4094009357) (lf 4094009357)) (node (lf 1794243) (lf 9445615752638705991700) (lf 1794243) (lf 1794243)) (lf 1076488969238724782)) (node (node (lf 927828394254614662) (lf 13087637548) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 8412616116499787612212) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 129757271130206) (lf 51132995510293) (lf 51132995510293)) (lf 17114833147)) (node (node (lf 88520954912905) (lf 107214464090164) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557187741) (lf 8781641045777941495816) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 122058407919676) (lf 68725987057749) (lf 68725987057749)) (lf 8658083905)) (node (node (lf 53330676293657) (lf 126454307012636) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595480224) (lf 8707529813608332689422) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 134706081079493) (lf 3227941))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (node (lf 129754989985965) (lf 138553766936676) (lf 129754989985965) (lf 129754989985965)) (node (lf 1695823) (lf 9445804903823055896596) (lf 1695823) (lf 1695823)) (lf 1657395038999150640)) (node (node (lf 29139004497941) (lf 15301959780) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 81372987424776) (lf 1515671) (lf 1515671)) (node (lf 121510330671253) (lf 7231970441589584003104) (lf 121510330671253) (lf 121510330671253)) (lf 114852675792889672658288700)) (node (node (lf 51129505521677) (lf 1135012668542779456) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592315) (lf 6936642381429482881036) (lf 4362592315) (lf 4362592315)) (node (lf 9298154428528259072156) (lf 8781641078763290329156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304291885304)) (node (node (lf 3557138473) (lf 102265856147496) (lf 3557138473) (lf 3557138473)) (node (lf 125908377215173) (lf 8781442890692871716878) (lf 125908377215173) (lf 125908377215173)) (lf 130857387475110) (lf 3424565))) (node (node (node (lf 9740205152083657170950) (lf 3473779) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 6641611578635998052380) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 130853695766576) (lf 16040714439) (lf 16040714439)) (lf 8121131093)) (node (node (lf 6641530511650192507012) (lf 1026904287253135384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 7231844327605877866504) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 8707863089876363362336) (lf 16711868629) (lf 16711868629)) (lf 139104127525053)) (node (node (lf 846764701413179532) (lf 1144031962425442390) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819226783) (lf 7231844329804901122060) (lf 12819226783) (lf 12819226783)) (node (lf 1004422578034032798) (lf 8707863110767084290118) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227913)) (node (node (lf 15503532199) (lf 125355869110316) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 129751902421006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 105564793733166) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 87970862596116) (lf 44535120453641) (lf 44535120453641)) (lf 8389500973)) (node (node (lf 756688309476966532) (lf 3424633) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 9371783744745506291740) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 130854501072956) (lf 1712209) (lf 1712209)) (lf 7852564565)) (node (node (lf 7822230220957885309060) (lf 878304192388087836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 87970057289736) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 8781713116566119088160) (lf 16711852233) (lf 16711852233)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615890572) (lf 136352529055840) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222010401) (lf 8117360102938608271372) (lf 35738222010401) (lf 35738222010401)) (node (lf 70925010329693) (lf 140750776959046) (lf 70925010329693) (lf 70925010329693)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 163831125229612) (lf 105565599039546) (lf 163831125229612) (lf 163831125229612)) (node (lf 876635) (lf 8707583860102396117012) (lf 876635) (lf 876635)) (lf 8523735143)) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681343016) (lf 7379562407478526738462) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 122059750096976) (lf 14430150867) (lf 14430150867)) (lf 206716307144760)) (node (node (lf 1253401) (lf 107213927219244) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 8191246156226359771144) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967087323) (lf 122057602613296) (lf 14967087323) (lf 14967087323)) (lf 1153061709118554302)) (node (node (lf 999887088878010510) (lf 86871887822876) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115557171361) (lf 122055186694156) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772459235) (lf 140752253354076) (lf 15772459235) (lf 15772459235)) (lf 3227927))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (node (lf 7315267629) (lf 138551887888456) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226382986) (lf 8707800032884510294036) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 7449976913)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 76974940848136) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832804051) (lf 2097280) (lf 14832804051) (lf 14832804051)) (lf 17114816731)) (node (node (lf 12416393365) (lf 1144021519816441908) (lf 12416393365) (lf 12416393365)) (node (lf 106115557138589) (lf 130851011411976) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839366271999406669852) (lf 8117459212916736180292) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067553)) (node (node (lf 10625756967207516209176) (lf 94568603549726) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 811075) (lf 120955809267726) (lf 811075) (lf 811075)) (lf 1099008066820260036) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 120957017227296) (lf 6375989319) (lf 6375989319)) (lf 1666398940121808978)) (node (node (lf 83418980840616371656237074) (lf 16912572540) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 8117233999950018412552) (lf 1515577) (lf 1515577)) (node (lf 1540282755446358038) (lf 7674728328156437577760) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 139105067180221)) (node (node (lf 51131384569869) (lf 1035937874786959432) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 96766418878476) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 140750642741316) (lf 53332690001951) (lf 53332690001951)) (lf 141304157634752)) (node (node (lf 1315106070263595048) (lf 125355600674856) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 8412670172895966150788) (lf 7674737325460087685134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 893035) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 136351119769646) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 114359142055956) (lf 13490512069) (lf 13490512069)) (lf 139104127639725)) (node (node (lf 900812294652502150) (lf 3539321) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071953480082833550) (lf 9298113862040845713436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912791199944) (lf 122058944790596) (lf 114912791199944) (lf 114912791199944)) (lf 16712114405)) (node (node (lf 5838659603) (lf 1026927927893983260) (lf 5838659603) (lf 5838659603)) (node (lf 16711622809) (lf 96766150443016) (lf 16711622809) (lf 16711622809)) (node (lf 117661972889752) (lf 7674728336952530599984) (lf 117661972889752) (lf 117661972889752)) (lf 14093889002893577404478)) (node (node (lf 34636831121423) (lf 139651063988320) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862469153) (lf 8117414146134136815628) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329633) (lf 120960238452816) (lf 70925010329633) (lf 70925010329633)) (lf 3211535))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 8191147083631627206676) (lf 1794253) (lf 1794253)) (lf 140203773485287)) (node (node (lf 1215997190170861574) (lf 10469531676) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751766697) (lf 7379508371979579588652) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 140751448047696) (lf 14430134419) (lf 14430134419)) (lf 17249018041)) (node (node (lf 31338296188937) (lf 963865987097739310) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860061) (lf 8191291192222633558024) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846151899) (lf 140749300564016) (lf 16846151899) (lf 16846151899)) (lf 2105473)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 140746884644876) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 140752387571806) (lf 1876069) (lf 1876069)) (lf 3522841))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 14362083414) (lf 7315234829) (lf 7315234829)) (node (lf 14027432077) (lf 8707854076080038838292) (lf 14027432077) (lf 14027432077)) (lf 7449747505)) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 134152768102548) (lf 8190984947447971807240) (lf 134152768102548) (lf 134152768102548)) (node (lf 14832804037) (lf 7231916398394055458848) (lf 14832804037) (lf 14832804037)) (lf 2072701)) (node (node (lf 12416393353) (lf 900825487919087680) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472861) (lf 5903597691702104670220) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733455517) (lf 8117504248913009967172) (lf 121510733455517) (lf 121510733455517)) (lf 8658034753)) (node (node (lf 864779649745649816) (lf 10603986974) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 140747018862606) (lf 1859779) (lf 1859779)) (lf 1612349146651181094) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 8412426952121298173980) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 107763951239216) (lf 6375989263) (lf 6375989263)) (lf 2056419)) (node (node (lf 99516339626131) (lf 774702708119928856) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 8781316786604770230280) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 8117504229121800667168) (lf 14967038151) (lf 14967038151)) (lf 141304224719037)) (node (node (lf 103914654638221) (lf 116561319559252) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 120955675049996) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664186958) (lf 8707800060372300988486) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3318163)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8781587005880947834894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007723) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 105565196386356) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 129752305074196) (lf 13490512009) (lf 13490512009)) (lf 1067481769849749676)) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1026906483659112476) (lf 1450033) (lf 1450033)) (node (lf 14027423944) (lf 140750642741316) (lf 14027423944) (lf 14027423944)) (lf 16980549845)) (node (node (lf 10671562903) (lf 810734803673841694) (lf 10671562903) (lf 10671562903)) (node (lf 137451705696443) (lf 7305793433487435923464) (lf 137451705696443) (lf 137451705696443)) (node (lf 136353670561944) (lf 108863462883376) (lf 136353670561944) (lf 136353670561944)) (lf 141304358985951)) (node (node (lf 10551960982613844549654) (lf 85772107743256) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 96718788228421268019740704) (lf 108861046964236) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010214945) (lf 129756331606096) (lf 70925010214945) (lf 70925010214945)) (lf 3326223))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 499757) (lf 12885688384) (lf 499757) (lf 499757)) (node (lf 1794255) (lf 8781496937186935144468) (lf 1794255) (lf 1794255)) (lf 140203773255855)) (node (node (lf 9961593105864873598982) (lf 11275427880) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105564995961004) (lf 9298113870836938735660) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995625029) (lf 130856648556636) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675)) (node (node (lf 88520954929289) (lf 963869285632622644) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570745373) (lf 8191345235418162102280) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605909) (lf 8781541995173441486908) (lf 68725718605909) (lf 68725718605909)) (lf 8658083961)) (node (node (lf 53330676293663) (lf 117658213859356) (lf 53330676293663) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 7231790287708884205582) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315693637) (lf 140753327095916) (lf 7315693637) (lf 7315693637)) (lf 3326241))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 16912449632) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 130851816718356) (lf 15906611405) (lf 15906611405)) (lf 8657707057)) (node (node (lf 46730922074131) (lf 1138784) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396149973103722518) (lf 78074452492296) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14295802005) (lf 8191147090228696973344) (lf 14295802005) (lf 14295802005)) (lf 70926889361469)) (node (node (lf 33537319477269) (lf 105559559266368) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100905906333) (lf 8707502790911056789516) (lf 139100905906333) (lf 139100905906333)) (node (lf 995415378645057692) (lf 9445669822222513602628) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304359002305)) (node (node (lf 105563922088088) (lf 139648580960286) (lf 105563922088088) (lf 105563922088088)) (node (lf 11953868501719538221060) (lf 8707583856803861233678) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 130857387704518) (lf 3309873))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449600047) (lf 7822194192156302082076) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 122057602613296) (lf 16040730831) (lf 16040730831)) (lf 2007157)) (node (node (lf 99516071190661) (lf 963853892469833752) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 1114120) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 8707854082677108604960) (lf 122609976533143) (lf 122609976533143)) (lf 139104664527069)) (node (node (lf 121506572181645) (lf 1026938372113596502) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 130851279847436) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 8707854103567829532742) (lf 140202699612375) (lf 140202699612375)) (lf 3383707)) (node (node (lf 11342766243) (lf 116559775957036) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489772093634) (lf 8707863079980758712334) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943843) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 126455917625396) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027399305) (lf 7231844334202947633172) (lf 14027399305) (lf 14027399305)) (lf 1957999)) (node (node (lf 1206988891270258692) (lf 3359103) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362477615) (lf 9150611967044938924060) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 129755660517446) (lf 5704933395) (lf 5704933395)) (lf 16443416757)) (node (node (lf 10671546503) (lf 1144021518340046878) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 8707745983091911983112) (lf 1548349) (lf 1548349)) (node (lf 8255152219) (lf 8781587024572645507120) (lf 8255152219) (lf 8255152219)) (lf 140204578824415)) (node (node (lf 122606352326799) (lf 125354526933016) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691323553) (lf 114358605185036) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 8707863122861712195676) (lf 6913040483) (lf 6913040483)) (lf 3195157))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (node (lf 7315365933) (lf 139650862661696) (lf 7315365933) (lf 7315365933)) (node (lf 1925315) (lf 8191246162823429537812) (lf 1925315) (lf 1925315)) (lf 1144045712696787118)) (node (node (lf 927837190347636870) (lf 11678081070) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094074901) (lf 8412616123096857378880) (lf 4094074901) (lf 4094074901)) (node (lf 64327135043605) (lf 130856782774366) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019)) (node (node (lf 101715631349909) (lf 1026927929504596020) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472891) (lf 9445723832432693313544) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 129754989428796) (lf 53332555767837) (lf 53332555767837)) (lf 70927023611969)) (node (node (lf 10625612834976808796184) (lf 136349911810076) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602264933327044768) (lf 8781316789903305113614) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1099008066820260036) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (node (lf 129754184654988) (lf 138553901154406) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465223) (lf 96767761055776) (lf 5436465223) (lf 5436465223)) (lf 958563)) (node (node (lf 46732801155093) (lf 15302418532) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 5903624711100845686792) (lf 1564839) (lf 1564839)) (node (lf 134705007206549) (lf 8117414157129253093408) (lf 134705007206549) (lf 134705007206549)) (lf 141304224768237)) (node (node (lf 51131384602653) (lf 1144019867797536832) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592303) (lf 8117234002149041668108) (lf 4362592303) (lf 4362592303)) (node (lf 1135028616360984732) (lf 122058944790596) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 1157564759124410560)) (node (node (lf 6778363945) (lf 105564391079976) (lf 6778363945) (lf 6778363945)) (node (lf 8412670172896167502018) (lf 8117414147233648443406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1071983720075411622) (lf 3359031))) (node (node (node (lf 9740205152083657170948) (lf 3506547) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221927) (lf 9371756723147742019612) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 107764756545596) (lf 13893165199) (lf 13893165199)) (lf 8121131061)) (node (node (lf 7822122132367603810436) (lf 1035911486507892760) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622761) (lf 7305631303900850290696) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 9445732852826087604256) (lf 14430150809) (lf 14430150809)) (lf 9445872513900345131228)) (node (node (lf 990879889489035404) (lf 1144031966183538774) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325167) (lf 7674566187574735667212) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088606) (lf 8781650087062056714310) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326217)) (node (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 130851414065166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389501035) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 109962840309806) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 96766955749396) (lf 44535120437257) (lf 44535120437257)) (lf 68726792429613)) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458745999) (lf 954848889352650780) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 108864805060676) (lf 6510223433) (lf 6510223433)) (lf 7852564533)) (node (node (lf 1677910035) (lf 954848892238331932) (lf 1677910035) (lf 1677910035)) (node (lf 16711688377) (lf 7305703361494888349704) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 7231970450385677025328) (lf 14295834777) (lf 14295834777)) (lf 9445872510601273245884)) (node (node (lf 1302559) (lf 138547794247776) (lf 1302559) (lf 1302559)) (node (lf 35738221944865) (lf 96766418878476) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690051105) (lf 8781713137456840015942) (lf 53332690051105) (lf 53332690051105)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 163834346455084) (lf 12483035194) (lf 163834346455084) (lf 163834346455084)) (node (lf 1486246157188972610) (lf 8781370836397368541204) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7449927727)) (node (node (lf 918828892453707914) (lf 10201686040) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524526761) (lf 7822284265248361283614) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 1704016) (lf 14698586323) (lf 14698586323)) (lf 206716776947768)) (node (node (lf 18143619768341) (lf 1026927928967725100) (lf 18143619768341) (lf 18143619768341)) (node (lf 33539064504349) (lf 108860778528776) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853203) (lf 8781650074967428808752) (lf 14832853203) (lf 14832853203)) (lf 1153061709118423230)) (node (node (lf 999903581619609750) (lf 92369446043676) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557105825) (lf 8707863078881247084556) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 8781713149551467921500) (lf 15772475619) (lf 15772475619)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 14227865684) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432133) (lf 8781587009179482718228) (lf 14027432133) (lf 14027432133)) (lf 7449976881)) (node (node (lf 5570207763) (lf 12886040640) (lf 5570207763) (lf 5570207763)) (node (lf 103366442524820) (lf 5903588682303826657288) (lf 103366442524820) (lf 103366442524820)) (node (lf 14295916741) (lf 130857722298476) (lf 14295916741) (lf 14295916741)) (lf 17114816699)) (node (node (lf 101715631349897) (lf 900822189384204346) (lf 101715631349897) (lf 101715631349897)) (node (lf 139101174472885) (lf 140746616209416) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492374438441861148) (lf 8191246189211708604484) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067521)) (node (node (lf 106113677910173) (lf 95668115193886) (lf 106113677910173) (lf 106113677910173)) (node (lf 1614019) (lf 122055320911886) (lf 1614019) (lf 1614019)) (lf 134156258156740) (lf 3162411))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 3288719375) (lf 8412616101106624823320) (lf 3288719375) (lf 3288719375)) (node (lf 7449731143) (lf 1310752) (lf 7449731143) (lf 7449731143)) (lf 2056437)) (node (node (lf 83418980840616371656237060) (lf 16913031292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543157) (lf 8191020976244990836744) (lf 4362543157) (lf 4362543157)) (node (lf 1540282755446259734) (lf 107762877497376) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 139105067049149)) (node (node (lf 88521223348365) (lf 1135017070347386952) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341883) (lf 103363488743436) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 8117504250012521594950) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 1315106069726691332) (lf 136350717116456) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1630279) (lf 8191246159524894654478) (lf 1630279) (lf 1630279)) (lf 8255299691) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 138550143057966) (lf 3288670217) (lf 3288670217)) (node (lf 110514274869385) (lf 120956211920916) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590573)) (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731410574) (lf 963856088607408156) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912791199944) (lf 1605700) (lf 114912791199944) (lf 114912791199944)) (lf 16712114389)) (node (node (lf 5838725143) (lf 1134992877333479452) (lf 5838725143) (lf 5838725143)) (node (lf 8254890043) (lf 7231970428395444469768) (lf 8254890043) (lf 8254890043)) (node (lf 136353804877976) (lf 8117450194722365145136) (lf 136353804877976) (lf 136353804877976)) (lf 14093889002893577273406)) (node (node (lf 52229017165839) (lf 1135032459752079460) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288241712) (lf 103363488743436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010313297) (lf 8781641085360360095824) (lf 70925010313297) (lf 70925010313297)) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 401453) (lf 138550948364346) (lf 401453) (lf 401453)) (node (lf 1925325) (lf 96766955749396) (lf 1925325) (lf 1925325)) (lf 131407411994799)) (node (node (lf 1216014782356905990) (lf 13087506460) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 864788446912544936) (lf 8486403088396713525292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 122060555403356) (lf 14698569875) (lf 14698569875)) (lf 140754200461496)) (node (node (lf 10330428900450345598996) (lf 864790093830291508) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977645) (lf 114358336749576) (lf 35738221977645) (lf 35738221977645)) (node (lf 1126021967399051474) (lf 107764756545596) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 70927023841401)) (node (node (lf 18144022470681) (lf 105563585773596) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695665) (lf 8781713105571002810380) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693667) (lf 8781713150650979549278) (lf 7315693667) (lf 7315693667)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3342687) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 125358687682646) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738501) (lf 122055723565076) (lf 14832738501) (lf 14832738501)) (lf 8657936465)) (node (node (lf 115458788458643) (lf 14228217940) (lf 115458788458643) (lf 115458788458643)) (node (lf 134153036538004) (lf 76974940848136) (lf 134153036538004) (lf 134153036538004)) (node (lf 16443482325) (lf 7305703374689027883040) (lf 16443482325) (lf 16443482325)) (lf 68727731888189)) (node (node (lf 6789122479188201341064) (lf 954868683447631936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996946589) (lf 6936615359831718608908) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053766813) (lf 8191291225207982391364) (lf 139103053766813) (lf 139103053766813)) (lf 70926620958785)) (node (node (lf 88521290514584) (lf 125354929586206) (lf 88521290514584) (lf 88521290514584)) (node (lf 1613893) (lf 6936696425724523053070) (lf 1613893) (lf 1613893)) (lf 1612349146650951718) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 9297870667660967264284) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 108863462883376) (lf 7449731087) (lf 7449731087)) (lf 2056403)) (node (node (lf 117108525670547) (lf 810731505138958360) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 96766150443016) (lf 4362543145) (lf 4362543145)) (node (lf 14967038103) (lf 8191291205416773091360) (lf 14967038103) (lf 14967038103)) (lf 141304224653533)) (node (node (lf 121506840682637) (lf 1026937272601968724) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 122055186694156) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 8781587036667273412678) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3449251)) (node (node (lf 3154452519) (lf 102266124582956) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 120955809267726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040960235) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 109963242962996) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399365) (lf 130851816718356) (lf 14027399365) (lf 14027399365)) (lf 1135037413930401964)) (node (node (lf 147336437276676) (lf 3416479) (lf 147336437276676) (lf 147336437276676)) (node (lf 3288719405) (lf 1116978477548699676) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 120959567364166) (lf 1728595) (lf 1728595)) (lf 16980549813)) (node (node (lf 10268893319) (lf 963857191004717086) (lf 10268893319) (lf 10268893319)) (node (lf 137451705696443) (lf 7674728314962298044424) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 8117504237917893689392) (lf 1794139) (lf 1794139)) (lf 141304358985919)) (node (node (lf 88521357582479) (lf 94568200896536) (lf 88521357582479) (lf 88521357582479)) (node (lf 96718788228420168508112928) (lf 8781541968785162420236) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 12987084341976450695248) (lf 130855843250256) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3358995))) (node (node (node (lf 106501) (lf 3539287) (lf 106501) (lf 106501)) (node (lf 368653) (lf 126456722931776) (lf 368653) (lf 368653)) (node (lf 1925327) (lf 107762072190996) (lf 1925327) (lf 1925327)) (lf 1144045712696983758)) (node (node (lf 113811198828687) (lf 13087604776) (lf 113811198828687) (lf 113811198828687)) (node (lf 105564995961000) (lf 1135001672419639340) (lf 105564995961000) (lf 105564995961000)) (node (lf 46734814781461) (lf 140752253354076) (lf 46734814781461) (lf 46734814781461)) (lf 8523833403)) (node (node (lf 10805780631) (lf 98965375418420) (lf 10805780631) (lf 10805780631)) (node (lf 95509714830349899516968988) (lf 120955406614536) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 51133398294557) (lf 114361826410556) (lf 51133398294557) (lf 51133398294557)) (lf 70927023808609)) (node (node (lf 53328528777241) (lf 10469769244) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 8191020979543525720078) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 140753461313646) (lf 7852564549) (lf 7852564549)) (lf 3178789))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 17046683744) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 140747421515796) (lf 14832738445) (lf 14832738445)) (lf 1657395038999380016)) (node (node (lf 46731190509587) (lf 786499) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564857) (lf 78074452492296) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 96767761055776) (lf 16443416725) (lf 16443416725)) (lf 68726792364093)) (node (node (lf 51129505521685) (lf 1026927930309902400) (lf 51129505521685) (lf 51129505521685)) (node (lf 9298023808194401697964) (lf 81373255860236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135028616763703452) (lf 120959433146436) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358969537)) (node (node (lf 105563922071704) (lf 95668786282536) (lf 105563922071704) (lf 105563922071704)) (node (lf 11953940559313576148996) (lf 7674638246268285353998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130857387704486) (lf 3375413))) (node (node (node (lf 9740205143286557491204) (lf 3359091) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468943) (lf 774704904257503260) (lf 7449468943) (lf 7449468943)) (node (lf 14027448463) (lf 1441840) (lf 14027448463) (lf 14027448463)) (lf 8389599349)) (node (node (lf 117110136316053) (lf 83572212629528) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 129751499767816) (lf 8120639529) (lf 8120639529)) (node (lf 999917328870719638) (lf 8781641058972081029152) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104664527037)) (node (node (lf 121508719730837) (lf 1035945571368353878) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 140746884644876) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 8781641079862801956934) (lf 140202699579551) (lf 140202699579551)) (lf 3178761)) (node (node (lf 11745435815) (lf 117659287601196) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 8781650056275731136526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846282987) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 828759099802173576) (lf 136351522422836) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 936859236700815496) (lf 7674566191972782178324) (lf 936859236700815496) (lf 936859236700815496)) (lf 7449960551)) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703017) (lf 9371972895929856196636) (lf 3288703017) (lf 3288703017)) (node (lf 6107619411) (lf 130855172161606) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 9445615746041636225032) (lf 35738222026805) (lf 35738222026805)) (node (lf 6376087635) (lf 120958090969136) (lf 6376087635) (lf 6376087635)) (lf 140204578824383)) (node (node (lf 122608365609119) (lf 136349643374616) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744817) (lf 8707800028486463782924) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 9445732885811436437596) (lf 7181475939) (lf 7181475939)) (lf 3227925))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 7315234829) (lf 13422559304) (lf 7315234829) (lf 7315234829)) (node (lf 1925339) (lf 108861583835156) (lf 1925339) (lf 1925339)) (lf 1144045712428351662)) (node (node (lf 927837191354310794) (lf 13087653934) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7852171285) (lf 1026926274868412480) (lf 7852171285) (lf 7852171285)) (node (lf 12544308438262509879316) (lf 140752387571806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980599003)) (node (node (lf 10805780629) (lf 1116999922052169780) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021037) (lf 122054918258696) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057693) (lf 130854501072956) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 10625756950164884652056) (lf 138548935098396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602263833815416992) (lf 96766553096206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 134156258156770) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025420) (lf 139653412798566) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 103364830920736) (lf 6376005711) (lf 6376005711)) (lf 958547)) (node (node (lf 46732801187861) (lf 15436636262) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 7231790284410349322248) (lf 1564823) (lf 1564823)) (node (lf 9003002017000365523092) (lf 103364830920736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224768221)) (node (node (lf 33537050976269) (lf 109960491696200) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 81373255860236) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 8707863109667572662340) (lf 1826911) (lf 1826911)) (lf 1157564759124410560)) (node (node (lf 6778429481) (lf 109962437656616) (lf 6778429481) (lf 6778429481)) (node (lf 7822338331541218279556) (lf 103363622961166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227) (lf 3408183))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015240155279) (lf 837755299040804892) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 120958896275516) (lf 16040845519) (lf 16040845519)) (lf 8389566565)) (node (node (lf 7822230220957885309074) (lf 1134990678310223896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 7674566185375712411656) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 129753110380576) (lf 16711868617) (lf 16711868617)) (lf 9445872513900345131196)) (node (node (lf 990895282853224596) (lf 125353654517856) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325151) (lf 8117288045344570212364) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 9445732873716808532038) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178765)) (node (node (lf 15503515811) (lf 138550008840236) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 140747018862606) (lf 1646665) (lf 1646665)) (lf 68726792478821) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p26484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a60fd85d892bf0dbc4af496583f61f5a4b1c2df029d24d66338b7102b632c2416c30d105a252449a495f83ee0aac144482d905a0c324aec015001a23860a48086905b0c0c71f882d11c1256e276857a92a713143394951827e03ea4a7c2fd129b1a5c1644949861638fa4a3c37d0c7524d649a8e3692870b7410c494186161aba49ac93511a90c36186882d8e962352352c67b01e21a9447b882c926f1a5c16649358e9e231a499c10f01e124c60b28c32925f058c5b6492d8862008400684fd0a020f7a48ac6bb0e4523fe44b882691fb0d1c17d8697059523ee11b8b628edf0b543f0876f0f5e065247bc89f11011f1617b87c491eb1fdc442c887110923ce34987008f8b084c35287c510ea2222478c2fb059523b647689870e86254a476c7410e9e256a43bc37f0345217e1938c3283530dc40d141a5834a0b7c0d447f9837e1e043d8c8910f611dce3b987f890670db4189430d91c20c34399893710661abc1838751125d20ce345874512811fd607881f10fb336e43d4c83310ea217a3bac68d0fae0b6435747338d220c04357430d916a0c34357868d0d161f640ef8745131d13fe44b87a8861b22d417482bb09fe138422084390126007400682d705b60c1c18687330a0a04043fa894f12a623cc06e810b10ee257447686bb0e4e157c2bd80f1034620b40d687750f4e04ba476c94f12a61104218855312b614ec625487789c2110421c87090ac615e462747f5803a003415d810111da1d444b580dd18251f763ba88770cc91f660ef897e8e670c3418388b5002a003404588f50e6601cc57a47d78b461762399c94d0ea2257a355c7f50d13225c3ec45c78eea1f7416a44ff8fae1abc18385c709fe1aaa2e3c7d70d5e171c1868307116a0054006808b0e661a22477c7f70f87221c3e146898d5e0c04186801d001a0404477893712d623dc344895e91df1abc186850d06020c1c16d82d7012623c449788ef0e7a04244a18e35122923c6006801d0d5e0c041868101060e1d444a788f3129a1a2606e868890b3227c42c47d7916a11042188015001a1a2c34786910fae24cc49a894109fe140c0458931126e154c47780730a762cda3ebc691001a1a34347868b116a1104218801d002a1f5c27f85030116154c0808e3911e2077c4b748f183be23ec4c7896301ba14ec0398ae48faf1a3445a81df12e9171e18385c70e6713ec355c9510ea225ca2e3c6ab060e171c4a7875112d51aae1808307125e1d4449b45c7860e0b6416b88b501261f5c35589510e66171c0f7892d052618cc39d897a8d5722d447e80dd003a0034180830d02020c1c00a84ff01161aac0068015061a13fc04588b511fa037400e830102021d44344895e8faf1f5c00e800d06020c3408088f091fb0c3418388f591e623b63a888f68faf00740068301061a040418382d703e21f5c2e388ed0e670b5c4a4831b0d8e1b044bd873312f123c600a800d11fa25dc06e84ff01161a244b248ed91da23c447f86c1063523b606e830d05ae005400684ff01161a244af89470e7a0c6c36389688faf0c341838015001a254447984ff01ba022c355c94d0d1301cc57445c78d120c34355830705ca10c4010800d06b60c7c16a87dd0eea1f5c16080dd03b6077c47a88ed11f613fc1ef88ff0c1e171a6f2c12f05aa37943d34e3f8d161aba439c87510e530160ad8c049c7b110421c80930042007c00a800d0af6044c0e481a29c771a6c1664e3992fe077c49b46fd8d761bf412987009c6f25643a889828f57056c5ab47718ee21eaa71ac577035523fe47b88ff0e9223ca719c073114d38c60a1808a9c5f08dc11c8b8893231d244c847a1913e20b2147c6bb0e490a3614682dd051d1c1e43687a08e071c1c333870286331b0418c4e2d8d261c14715c66d0b7d17060ff85a90bad0efe2e086690b8d0eee1df82d7077538a616b82dd0439389e0b78049014538961b987269c47059c710c091008e028a70fc3af073e0b8a70ec4ed07ed219e433880190fe20026e1c457008e05d405147d18092370a13cc27905aa1f4444387e087f30f241fc4e1b8122012422980a4844307ec2ed421b84360b641104113822a044c2bd84410051386604980bc9c2f080c70ac5a30bad384e04980bb017a0224043811f06f60c246e24e11889a11c42464dcb8122372a707c88f0f8d1dae04c87830ed620041eb4e0d8a8e382e3c28e0990da210a703c3c10b6a0f5a702c3c10b6a00fc1eb4e038bde07643e6c1ff03fa18ea3b6c76d0f9938062f784449bff00fc1e083d703d237f640287bd909a1ef26fdc52b0ce537e623a847705251f2644887c89bef09b405847b79ba61eda6fac0b11b9f373c3e44df388ee123a6e4c0371b9202626f8c03f041e100c6f7c05500f137b62f48269044d37ae18482189bd31394332882f1bcf225c43c4809911e20226f2c89f0fb9378e09581be9bc31f1c447877e9bbf016c0584ddd8896376e23a848e9bb302c46ebc423044d37563bf8dd3911e1e2a6e8c13505c5373e448878c9b9b21a442687869b9711340524dc983ce371e3c187bb90fe1eea24ac4770179124e24984290929214e42a885281e3126427240e981d203c40144dc583f60b8a18bc3790d8e0c5a6e1c45307c137061af81b5072936fe10185dc9b7b07ec2eb4dbb80da0ff21c7c2e7063e0e3a6dcc59d0b99) (q (ReplayFast.packedGroup 6 0x1fc43d147958fe21e523efc8910fbd002644880088f7322443dc47e190aa1f8241ac855106920a642a8828902321d44084817912e21e23b4c8970ed1205644b88948fd3225c3f440c9913e03222d0c84d0b411fb642687ec822321fc088480d90fe20323d2c88f0f491d9e44787669027223c424466590fa19923f1c87b0cc9168642b85a08a4720ec29147e19072148a213c817084d1f7e40a84268f4b204c21342d58fc60b523cdc7e105a91e5e3ef82d482231e9408840c98f2e03223ccc79b01911da63cc80c880131da400447678ece00226efc4691bbd3b2e02283e0918f0f1c463458181221602359c36b0d650ff61e483fc87eb0f241fa40b9812602e2060c093018136ee1e48dba89630f2c25840a78122029a054c0910151028604880a087bf0f1c1ef43fb87920fea1fbc3c907ed0f761e383dc87cb0f1c1f243e3878e0f8a1f0c3c707c102ee04980ba892b024c24a40a581220292051c091014502f624180bc91ef0f1c47b4ec988ee3952186c72d0619370e0488dc28fa30f1c3e84ec789661552762c0650276010c761c415010d3b063ff87789d7f11ec2224e838a523a0a72fc44f1cbd256e23c895a9d6b04ec7498217042a239475a81cc9d7b10a421a85549d7709ec1714eb9878e13341f24983890214944c14eb789060a0c31d4eb591ca024c1ce82ab05c6019c05c4eb3808a113c1e384cd08360f7a754c13b1d513ac61d68eaa9d5f00e412685b50ed53ab63bc878d00ee02bc0928187039d3aae030806305c53aa675480fc9c9f024422b8e4e9d53005c0424e698122115c0b78e688efb1fc43be4e27889e0244713408f89c20494286408d811a002c0474ea78dae151a752c0551c71379e16a86651bce1f7a05ec09300d20a1405e4ea385fa03ea741c5270ce535be6b7846508ce364a737ce8318c51f9616a87fb0fc920fe3b08e6f0ec51ec644286a0838b07143d8883e9d430f1c22383de96cf2d9c63fcc5f02b631fa74fc7790f0322443c04e9d87961112436c38d1a81210e421886d10053a6e29285549d031b1439347c79d021f1a74cc42d09213a5e13282269d2b11242484e9380be3a4602180849d1f1c6c143863c96c72d8c0ac815d16d92d8e632816516c53a3622684909d1728f451a873714713a260b3813f039d2176443885c9d0f1294339487990f21992742c11506f6068a741c15916d51e7672e881c8997113c265407d91221e7203dc07d000201ea265c3c70996154a26cc7850f660712265c4d9099639ea3cfc87f0f3d214644288509d03223c3fe4831910e20c273fc5250ab139f602f804101111ed63f887b49cf7111473cc5f70bea19ca05fc093017d39de1c381c09ceb0f1c022841b07c135be4138d6f08d635a2413c46108be35f227fc4ff104d39ce224848c9ce31c6431e4e6f8d161c1218ac6c1062939b62228e6b879a19ca734c04101451fae44887ea9ccf0c141da4e658b0a151a731c13b010d398602f8e188f131fc43c44e5f899a15523d9c86d0f653976448883e9cb738242a34e598a4a38d272bc6950dfd394e0488e529cab024c729c05f0175394622b80931c9f05bc0514e4d805a0262723c17103ad391610780789c7300b403c4e358e3215fa68bc04501151b8637086ed0ce5343e3568512961704fc4c8c4d501f90e861d083b105c51f5642687d4930706742bd497f9046211c24484210a89256601c8e3491ef012c22784db07bd23b601a8153012d23960cb819b05c5233e0f88db890d32134434458188a602a22bec581086a15f2465c437087e15ea463c04508360f8a359c6b30e6218a438648c381e622f617f82ca916301dc3c5c78b111e1dda455c95911da26444c1481985b60b5c0d5477b9032109a3afc7ff10391d2601c85778132122421cc7890fe2208a19dc87f0ef506d62598552803f06d44728439003e06b41a6833b077510e621c801f035a1d242bb833b803e06b43aa833b1c8d15de71c88b0887310e445581b111a910e6722801f036a06b419d88e5069a1d541dd401f918606b400f84390aee110c31e875e913b23dc44e475f835a230c2bb875f1179219644888648ebf024c3af482d8e5a20b22bbc0930aed230e00f8441087215fc72348a78d560b023afcbd9044709dc695401f803e231a0dac22303690cee2208439012615fc2bc84ef0351088e2188439092106d60d6809311aa06d43af88cb114e06cc4588e4d06e20ed40d1834906760b8445c88c30512088c45e48cb9c8e1d7c0da8091035a23543668441086238f427e8501125a154c46788cb02fa14ec4bf8d171a1e101c5854e3d888210e471e83730af1391e0d68093034a391a3afc6cd0e93110421888ab0ab2393a0dac093035a235436684410872231c3a4801f036a06ec696875f034a229c28185789c9f02445b2815b18e539360498e4b85b60b5c0d14e39812638e2724c89f1139391e4588e4598ea024c0c78bbe92b323b44ac4e43931e0262720c78d0fff22443ff4e3986e20ef416d81a29c6b38d404b4e3789a2155271ac3d5131f1e243f888068aef0dec14482e10345044e406887f0f1d007e0d68021003e003400a8439012606d40d2857706fe068c08988d50376229a0dac8b1036a23524bfc00d002a25e60a1808692ef037462b47db910e1f6a3f3c89f0fcd25d60fb828905ae08624b7c37b0511) (ReplayFast.packedGroup 6 0x1552814c0671c3d409e0238175015140960a885469f1f00bc7c75023898a133c7bb5021a03e10e4435501f805a40760ad8096a0371e5c244501982de3e1a09bc14b026e0b8a77ec47f1df9405e77d87769eeb186c30a86bd1ee93ce611b8f38a02b12040ce80baa02710fc308501187660ae2807c7951045403640d8dd3112d21ae2c884888f7f1efc43547978efa208a3b4c7690f2d402e11b8dc8a01301547abc02d1ead401e3778552901b203440f4f618bde0a0c24180bd1ec218526e6cdcd01311f4e6e987d29cf70f2473d4e07807e1f1c70350059ba61472801c5ef0c7940063ca877a9fff00cc2348403112e39041eb4ffd8d360b220a6c14d054e04547494ffb9bfa0f5a7fcc5ad0fa13fde0a18e929bfb37f40f3427986c609e27fac20705653d9e2338f669fe73aec7f8c1a101753fbe2d186729fdb14b42958fc69fd71f944464fe9807e16d41ec4fe78bca1e9228ec05b08d202ba28dc51d0a3600cc20183eb00ee042c1ea83d707d60fb425c859d1bd13f9629281751c6d3f8e2f287de9f7b13547de4e539ca60dec7304fe18ade13841fb4e7b88f639ea7efc5e50466089a7eec5e5044d3f6e20a885788fa01941fc885707ed3f6603283c9082a209a6fbc46f1bed3f5e36885930a953f5617686a29fa709dc6ef47c38f86084a7e8c52509da3f4422285a707f93f4627685d707f91c1e40188070e0e1df4071c0e3000a01da316c52509da0ff431685789f9f12cc1ea4fcd87020ada760c04f007a3e3c7608f3b807a3cea7e5c25501493f2613b8ef49f43063c2c38fa09f8f16e42dd86729f8b39746e84fc39ba23e6c3ca88469f833b546e78dde9f7f13347dec40d07bd3eee0ff85a903b1053602f8ebb10fa05047494139829a04e41714e6d8dc63ddc7364f4b9e2a3d2a7dcc6930b7d3ede23587a49d7702ec75d8e189f6b3dec04e4285850a0a1c1714ebb86f63aea6e8c5871ba13ece29285529f631de43c08e129eaf054c7ab8f8e9f5f17a41134fad80ce01a41714fab905219927d4cf77088920be24c84e5097e23fc4174fa780963e9622884d507bd20de3f2883709ca03c428d85449f47373c0594f8987923e227d0cf9b037e3e7e3d987909c63010c7184f9d80de0b8a7cdc46d031e02ba7ccc04309a2050c07e4f9789d212c27cac0af1baa025a26ec4550dea13742ad4f93809e01da7c8cf7b012d3e3e09580769f1b0fb408980ae9bb3099c6ec4f8b8082028a7c4c5ef1d7d3e1e22c8255014d3e1612180989f073de46ef4f81860608627bfc0fb0d3a03f272ac19d0902395244fc483113d3df604c8f7b931e0f5a7bcc78d0f0202627bbc5f31eeb17c43394f7381f603f434e82c89ee31a6c1674f6f87da09942e4863a8a871b342a14f6d846e3b562f48ed49ed708c47264f699d0619cc2f984449ecf17a43ef4f658b5a0f5a7b1c3c708a211127b0c7d70c75264602589909eab090c1078f551d4904161f681131bbd03fe082800f01fd3d7e121820f1ebb393474f8e389eb7052c0eb460b88a216e42dd83db1d06156c30584449eb311543088e9d8dea1b8c7418e9d0ce50dd61ba83149eaf3a7c04b4f559d3e39327a9c16109762562786cf0d1c992c2e0258b0a9ea31dfc7a7cdd31e4d3d362418e529e970f1c7a4c3e107be11142dc85bb094e14b43394f4786160862782c0451e093d1620d80869e8721f40424f418dd219ca79fc4550dde184279ec04502923c1279dc4bb07a93ce63b38f309e6f095470d4f358a9e1494294872b0ec13cce36686109e631dfc04e4f2f8eca1d8c796c6bb0e553cae1bc86c70e553ca678c83d69e4f099c6ef4dd79bae221a792c46f04ee221a791c429086e1852790cde1044d3c7e05d806705c53c7626a83e49e3717bc30a4ed988de3b6278cc5ad0c293c5e0a480849e2b17cc2f88f13898e134c3394dd18a3215120a3c1471ba13c464038f0f8f12025a786c03908063a94785c1dd07ad3c2602284d51dd53c1e34a8700895312a40674f05881e01940434f038eda089a780c5ad1dff10343e84efd8e3215e208ec119023a00a277dcdd3015d3be610382b69def037403a4ef5816a3bce6e782269d73012422b8eb88bff17fc2a44ef1802e021a777c6c50ce53bb634c85be9dd7106c1ef4ee9887e20e2773c4ed07e93b962d681e69dc7099c771878d01613b8e3e485e504ce089a770cec107ad3b7e0a4808c9dbb089c3e7877a9db7114c02480a29db3013c6fb4ed78766075240bc81710b53b5613b822687df13841f74ed387660ada768c161006a0272767c04b07c93b3621285469d6312ec1ec4eaf8d1a168c2df4e918e321d82747c13510f939660228065081e022271ac79b114538761ce8eb09c2700b404b4e0382763a426b7c44f0096136c1f2489f8506386244bc04f015d225623d83f691230a0c447c483017d221e02780b090ff11f403580c084db09b46ef487d842a21ee10b82e290f311f403580ba90eb10d4701485780be384a3b5c0390ed521561e08eae909b11d4248484989063a3a41dc47f1ce120e623f8e34904f11e470e43d587820f521ecc3c107b10f4e1e083d287af0f041eb43ef87860fba1f6c3c307d90fae1e183ea871f0d6c1c747fb9ade117441347f188fe39623ccc7fb0f311eb63fd87ac8f37221c3cd47ef8fe21fba3e7c7f10f9d1efe3f887be8f47))) (q (ReplayFast.packedGroup 6 0x3b2483f912686eb072486d433f867e0dd231cc63f086e18e2054c459015118d62e184510b7d18c6318863508892d9e35a86da8d0f1a1c1604b6396c62d9a8b4c565126522f634e80f71179459e0f986271b71453e33c82f70d4522661b3914e8f631ec444c51658f42224a7f5c1091fd5458e085812ea2c337847ee515f85f625328aec0f302f51f9e3f383109d0b024c742515b86fa1ca28acc4631df73bec70951579c921c328aac81511053e8e2378fa31da9371e6e381e88de71bcc2ac470f8d6e1c3a7d8c02d009e3ec403c515385fa38ea8a8c5ad1f21453e35b85670e1d375e3bf8dd30f0e1db46eb4f6f86021a44164498788d23dba4b5c265056d23c634e80f911e1241e48389870a8225aa8a6c6f10c2d452e129861692e31bec30b490f847e0272483c9070a7a14fc4b84907920e14ec48749178ac6159c48b48d591b2235401451498822124a83fc37b20fd25e60218978a25744ac2b751478f2a213a8a2c30905c5450e0ad809aa28300dc7c251378dd644da89fc6f90ce5014e0288052a27b13c42e982e2a27719cc73c83cd208d44e62268e229bc7055c6f151378dbe19ca89ac47d00d621e41fb818709c215ba899c2ff058d3b9e23c8ee6a1cf13b4873479d8f3a151a898c2831185015e02b8189015d44be0a1808ca02f405c03b512d80ca0fe2895c84f0f2a02ba894c2bd1441449e02f8494a24b01046e551239ba63c92890c05f042e085488fc8e50171391e1d38e46a23b1db4114511b82da0944050511985fa0b1a88bc15d1ced04c606581310201445613380b0916309dc458503188ba40c2816c42d2059444e02283e286cb0d943f25111831a225a887c48300d617441fc509588d24252047c78306761dfc404805508ce01dc04783ea9edf016c6e988091ede02c2886c45904ae029a87dc47121f53bae02084531dd5442e0ae85870a323a9a884c1590139441e019840707a9441601c83d49fc314644098dd30b0e3e6c0c7804d1fc142564048dd300b641d405784e1212940ce8198db8a20709fc13d813711ca0752880c4710822123287fc05507d943f612380989d8f054476350fb889a104c2464f0f8a8e3c3c423448b8896122a87cc19d10f1209e1e4840d104d43de1e48826a1eb1bc430950078a4a401a847d08f013543ce29290f084f309e411450f188aa401a827c2eb209d130e29d8681098543be2268f8a9f3b01b47ce50ed88a60f7a875c47108e613da874cd9508023602873c52508f215e2872c407009e118c3bf87831ba60cec05880af00f242dc084836903de0bd46f250e380920f92870c04f08c6406e80d807680a7014c2e350df893212fa410c82109113afe1e48ebea1bb01ac23e83f6a1b70c141dc50d9881a0f7286bc40709114356239848ca1930ffc8644963860a258c1dc50d3889e0f92868c3211429433e2349074a19b26544d580dd1365432e2318488a193113c1ee50c78dea1bac6da50c5936226cc1e889b8a187115c0b780a6a18305dc07f50bf86fe1ca285ecbe30b6a2fea85dc45702f202a2685c9f9090e27ca5c4cd0b171142e60198ee1216d42ae07b90aaa16f101c0198076a16b00e404c50b388c602c2458c463009e22c405850b18de6155a7c8c0391f2142be08d8028a15b17441fe50ab8d3a0b32685c2430492342a854c1190051429e2da8ba885df013c056429986ba0a640f782eea14b118c05940b580b611a405a50a3807a0f52850c43f085a18427eac67d1fa9427e4428870a13b00e472183d4a137013c03c476b87821daa720ce411bbd4266007800b02450fc627b83f10a29425e2fe87a49df7013c77d877ea12b061c2bd50938082021a848c16120c6423e7058544a11b41ac200908b903a1ffc79d50898a32117c3ef508789f60fda842c78310020f5425985568abb016c1f645578aae10b42ae428b86f60a2a833c7811ba6419c04b508380724072840c087011207dc6f5507f810e02240fb8138a0fb01047e5507b82f2094405350798612087283bc3a7056906660cf819910f941d602d83eaa0e701142078856a0e3210c2a447ef8fde211a09ec13d075a075a837c3d520db210c2a24f438276010c1ce83a7075a3dcc75580cb1e85388622c8e20a0d710044355069858603ea833c001015d41962f28228a0c700d40b08096a0c301541f5505f8072025a2ffc3c1007212ec0b080970efe1e0c3c287a5100238242ff83d88d7f021c044811510f90bbe17786bea0bb120c70c4fcb88b23f2a82dc4831cc1186e33c86a08c27184c217861a91df080c2eb41fd805207f417146bf842623bc1ca46bd8d7a1afc22250598b8616fc7d2c04b081a3e9282bc36b0e190a1e143819b017d41562008488a0a7115c0b78554a0a31a042a086da918701ac23e8e1886a70d4c461504f81ba04ba826c35f0e860bcc35188f50721412e2f78616a0931aec3934e658a323992823c52508fe1112822ce830dc6154a821c0372083093404c503f8002025a3e1c7c3113140f61bf872aa07712c47ba50398bbe1b3430b503789623dda418c65710e2198e42e88310b9a198c2725035886e232e465857906fe1c92819c1f3044d205e40b88ce8a37015428c851aa06301547ab803307821de4405881d00ee0fac24481290b1606dc04b89590f0620bc400868507ad40be0ce81d4a05b10fc30a502b887e) (q (ReplayFast.packedGroup 6 0x2b2923c433085612424a9c4cf12a5477e01c85530ab212cc0a891de80f7083c03d91409127161c44950b182ee42c2922c26524110fc626883f0a13313442ab433d867a0c52752c4031d49035606a807684bb09744fd45e7a486329a290c5e70a421e92277c4ef2131490e63b8653198149062008407164d48fe0a184d10a29031e0638664a47b100464d523b82e2155a91cc2fb05c548de42a8cc0a46b117c6d752339b5248c62c58748851701ac23e83f91186080c14542c3858603fa917c167014148b61328e06a457145c7f1522388be14647f19222a4530f047f1522784d248962f48edca44720748bb48cf9fc6212a0cec06b03391fd602a87f48c670cec6f8419d89da06742be83fd0c6603023fac0330fea01e2414d0df1052233a3fad06107da465c08587f4a4431d5414742cb917a0b2c34b8556874b05a41d281d6a42f253407f486787ae219c30441c58b0e442c0ae81c49bd30f04404851b0f491f8641a8932897312e425a8de88e0f00cc0958f3b0976055c38344c98992485a332c7e10cc9487e1328638a43b149477e84e90e32487489dc6df0dd644ea819c0f10f5240ca90ec55309f61d6a90dc5d307f948666798f3b1845485e0668f96a42b14647f1521381b2078a908c2bd03c518b61e4862ca41f13a477e4fab80d613b41fe486189323eac86f462d8c5a411a06ac0d50ecd20a64148860a41b207c7084e079c0e4822860c5b52211138e1b88349076905062838552824f05cc05041118b1636a2062c1410586430202ec0c500ba049c2718110a41705dc2aa52098bca08e411352078c8a34aa902c5b503cd480e2f281e70f7f1efc3045201871a16340e051ffa30220f488551fd857a0cda8fdc4570a4a05e42aa51f990d218228fbc15709763742145c8790516230a8facd6b08062cba8f9c5b5041e27928f8d1ef0aaa1be474151ef8ab2155c2678e82983f05640af8c1e981f10d42148558980b30140a9816118c930166028c0ea3db05640a98c0899db05640b28ceca3d7382c04e4ff180ce3fc28f4cfaf1b1d479e1e4841f11994796216843f0c2d478e0348eba99bb01ac43c81971d7531fe6428165196930860ac8c7e983730840b281611835308666e815f184141b625d906d1e75478620a91dca3bf02744c783d4a3bb05248ec51db84fe066c05c51d9810202328e2c6491b4946362008d729d2704ec74941a184a604ce37d86128247463479d40cb80ce068427780cb0266048a854c4550df637168e291d499fb160c2c78cfc90af33cc0b08c228103230c13f887908fa017c10b885701020fe41fb811f1b89215e10b88c304fe09ec43c847d079241fc02f885723720ff42e090a8a3af100467551d584a625c27b4c4551ed1474e87b8b3ea3a3056c6e851cf88aa184421f8552a35f10a48d751cd88ce4182738c481050617bc73851cb84762c428e4d1a71c213ede28c85e91f6d3fce240805f1fe5367e2c585951b3d471e409856ca38b10fc2ac51c387fe43da8e0c481033a02fa8dfc36d06290c6e18d8356a37b199c33685c29e3f239478f51bb943a189451151b9823e0b8a53ec2b3056a0c0c10e4a7b94fa18a453d51b788aa1bec0b88e7ea153017c049887d010242a28dac47723691d7e1eb875f22ed46d620e848aa21300fc7fd4f39806e3ce26ecc22f1bb141ae22e906aa173101c85c504d8cee4132316c4790c5941d62349074920f05444834f53805a44222d0c3c11ea50f161e285a09d6300f4758519388b2464a205c44708150dd61b883748263010c098455d88d21572387c3670e1d42b623d90aca0f7115c83d51b3889a029a143c483050d3e5e2958f969fcb115c7f24fbd80963ef2813c457204d23c61a288f0a2bf0d1c8af50ed809243b2871c45321c542ae17f90aa86a71a5c1a951b18d1a25028d7c4370c2d46b62f482288e87298c51e874314c925c622a8970a3570e9c15c51a98ece1ddc03c51a78ebe0f5a7d1c277031e3e8a8d2c473230d218e4318608a34714642b751a18c5215c2834c14520d1251e4a386369b7b168c6de4e478292391a718c4151c613b1e8828ec720bd467e1e08958a33b16442a24581809216028cdc40f1d9546662948fc6a32f015485b5195a11621aa747c45d080a43fa6f9c4491be5051e0a380871d1e02220a3c06300c2051c43e808ca327095c05251918a3242428c7c4492201398e0218e6287df17241f7857aa31b263c768518b8272022a470c05f11c146260328ec284b7096c70d4fdf880238123ddc7c904ce3f7a1c8c7bb0f95014e02987f30721461e225849080f73a7c03d4ead809e3ab28c2c0eb005145de22f8583091139ae259909c9c23117c8bb497f809e3e6a449c5190a8d1b6e3ee88930db51e8e1e58e6a8823104470840e38b22101c01984bb0256055c4bf877d0f46038a205c4710816123a8c1c06b104d3fd61328ff4a3030f0c28c84650f493c760258f1c9043151422f8e0910413d2e7a583dea2ff11b47f0517d808a103c1ef4fbf889e3efa806c463201a21aa8bdc7fd100e374c3be80b1053601e28bcc20f045e013c0188dd900f145de2c58488a0eb100c83a517580921334876512b831e11b42c38519225545ce208917189da14328b7c46310d545b623680ae9bb31ddc6e987790f9237628b5c473092141fe02f889e9def3bdc0f5463f80be) (ReplayFast.packedGroup 6 0x22c4a08514820f3b140838855052a329c84e803901321e0c40083d70d0a1dfc1e084631d521d246b985330b1e12d46f287a50cae167c2f68abe820f39ac0b581a108aa04ec08380ff042e0b244a6901309b949be6f28d96a4a32f24064823701a200e4928844b24da026483a877f0bde11d48808987164d49b62259101007202643c1833b0efe20246e9909d1d3e13fc64d5251979208dc0688af521ca329a83acde516891f86239925089ff00e484d82f5009e11a483a90ff0a3a377c08581f106d213fc16a8f9b0fc10a4e16b8292897317b425c44ff85ea013c44380af03de13fa7a1cf4303ad47ae3dc81e29eeb094c30986f71ee947060ad8165179d462601c816523d63ec287ac169074e075a7d8c6d51cc91fd622e8e8f0fea187c6f4449d84a643d2064c23710aa0324021849d02863ec46ca9173883a124a7d8c8551d5246246c04ea9807202643c1880107ae1e0440e877f1012374c84e8fb1219537962f491c0893b21545fd410780863aa2064c23701a2215401c83c117f62d0c74f8e4d009e04943bf8783213a374c19d84b321360bd41058767093a041c8728d95019204bc7cd8de51b5211a48b98d808193127406487a6a1cb393401c83a521c93796888876889ff04241b48de4897f12fc27f812ea4c31b542a5501788da405a8a8c15122a140ee816903aa4bb3f646cd4fb1957248120dbcfb1036e3e427d8c46300720a1c0d890d6836f07747d841b1836206dc80b52578ffa201c6e9877d1fe914de1ea85e90a6e1f7a7fad09b1fea221a058c04f2136118c7fa80b0a49f063c28e4e3180ca38c290fc5c9243d48162ae90cf0a3a377c0f98db90f5245a2901c2e304fa0adc60fc3730c792b0e60f8d3684fb09f45614eab87323aaa8e0c039249d44be1d482b8a067061c28e4f65883a44ba572c41d21a92b0e14082e2957b45bc21cc43921052aee05f8b049573377c313855c94cf11a402d855d219e3f4c02b8f9b20651f9e0ad815315c91f0635a87e70f811f1e1d182ae8a73042c41743a581321e0440e877f1ba6118c74f88970366432a17ec8011ec90bbe404877e850f118c40e881b103e1e046e9833b1c26225c0d78f9283d70ea415a40db87160cda05fc1eb017e0ffc06d828700be476c05c819724050a1e0f580db1186498405f40db84ca08fc06d419b8b6a48241c881e681b700e48b040bf807208fc05f83b3240902fe0f580bf01b6449c83f82ef24ba332a06dc265033502fe0f585fb012a0f3c05f82830906224405e8287118647040cb80db242e1244217863b0c7a176433886690cda13dc78f872724c63b4c184830b04c2143c1d284de81b707ac17780bf047e0a0c46183cf083e02f444881ad052a17ec01c83bf0b6a0f5c55c88070f12027493682b7157a087418482fd06160d741728a6715762b0c1ca867d01b60cc4453419b8072495a05fccc303d60bbc11f87c724ce11dc05f849500d249b40cd91c111863a5415b821d06163cbc01c85e1078216d46c28da507ae119c29c526d875a23923e3c23f04ca1f1a935cd911e623632934c52f0889499e3228ca6a4bb191492e4f319f6e059479852658766440a3e3ce050f8e3eba931c3b30569480e43e8ede85df480c4ce82eea4c3326c92fc40315e9495e2da83d7100a1db490442ef83d6480c23b872d05de0a0c05e828711864704248842f0c7618f42ec866d0e4d0bbe0f5920308ee00e411f86431d2a16d46d186d105dd480e3278ca6a05f405424091c100d209fc09b8f1f075a40ba6fec5b510cd263e768898f1d6107ae0f58dcd90aa26761ff8492853311b43d241eb853207ac6cc8dcd03d616d411f8039133a34dc3698207240526766e682070b6a08fc01c899d1bfa3fa24cec4b3047e07ac6e682070b6a00e44ce92029b9b21541ff8dcd1dbe07ac5974dcd83d616d492f823f053236646e68e4d0f0620047f484b324c6495c9305263933a49862f28608933b1b34368923b1b1907ae42a8299080207ac4bbc64f1b0907ae11f803901321e0c40087870f7a17ec1e783bf10aa101c1ff82990b6a3fa493081491d8a02344ce820703d6193c4bb52618c9e2d1a92fd25f1b2e497c14c925ca4bf0a64322864f1b6d49763218d98802300640088086a4b701941fd46f98dce1be47418673098a13ac75e84b1002e0fda92ccae902462cda92bc6d30da234dc90b8d38a4ab057c69c49319262312a929c15f1a7d405e0279016a42f11d474a5099827e05ac26892172131494629290949d5305ac75452058b6a381440287bd0eda48244b581e69d3f393474f8f929efb16b47be4299849a215414c814907660ffc01c808d03ae054404e87870f7a081c01c9204957f21cc3f142ef8bca219a056c2ef045a0ae415a820704ca02b214ccbc905322afa6e6c0391b9944f623d87650ec21ab438d8e399f3a0fdc89e83f8957f08fc55f41d39f3a43da056c04f1f6238e40a8877703a6374c0564abfa4a20ecc55f525187fe124c6534abf95ea0bbe01c8e4d009e1dfc3c18dd3067601dc03c8125040e0bba14cc24d007217ec1e783bf07661cb40d68855080e16d404c87870f7a45840f38299090e2afa29cc8050ffa201c43487a50f12182429c809ca49f09dc926cf21013145868b08098a4970a0438d863885df075415b818704ca0bba4b5c20712d5492613280ad830e)))) (q (q (ReplayFast.packedGroup 6 0x3fdc02ec05f1c32120421b842908b6230c0de819b10aa00e402e82170106329c2458c67213a02643a484b30f0616442c5859510020f5c2d68f230c22094c49b87c71b5a4274259843521e20bf48668c488f8f10d421481510aaa308202ec05f0172061c70c848108b6230c0cd907f1336319c4d88a0718861f1c50382e500722b0c04e877f0f0620041eb83d50d0a12dc6cb8039078220b46b58d9104e209d402e85210b62379a503c7490b16165415b83af1b5926c61598c671186066c02f8e1908b612044cd84350172094c653909d0e9212cc2c8858b056e0dc41dc90f11b351f1e12987c685fb10dc2148039012a05440c2809d0dde1e0c17e861093372154245498fa46633fa0dec23703790a3e0cb805f016e3aea0dec1bd00be066c42a8edf042e085488f8edf054e342c8ee907f1dbe08841538aaf042a085c02f91db1e3e365c6ca8625235e49941478ab0837b08dc0de827f04f6066c80982a713e506f611b88c320fe06f4110805f1c32120422d819b194e319c50387491486162c3138daa837b017c70c84810172023408a81bd045a0abc373c371034d06f602f89791c32120422d819b18ce06f462187490b16313a0decc6700be023409280b9030e00e40a9809d0f0a1ecc7e681bc89731bbc8ef448b897233fc01c8153013a1e0440e8d950916044482a44b9988a30949188c50891735b47088d7a83370ffc25c86e7224e09fc13d826508ee122c02f907f1be625e41ff8039131e08dc4cd8c53033604e4103808c9337054c01c809d0f0e1db47d792091b65263e67f8c2319e61f8611b85b5131d1b9e25c83ff00be41fc4bc87e104ca09ec13f86e7007220b4200823723ae30fc6c187ed11d920b66218cf11b2e08dc0a9809d0fdb37847d747e1918648f465346e782724762371c6e7227d13762c88d9e89730ffc76f821722420aac8814359830607321a7d1c117a205645ee41b7990605646344107869e040206dc4490fc21dfc3fe8ec6819314944ad40ad89a242c204bc0c9246e025c06d82370072025404c8783100206dc90c80ad0246041c0a98b3709ba363420e89f31362094c0c241b7a13a02b40918107166e06dc0a48ea91ae6105476f899b13e6085c06e8253058e285a056c0ad188645cc9369258815b312c01c80990f0220748728ea922ee02b492c41b7a2e6363206dc09701922ee42d08bee812f025c5e4923708aa032401c81b706b212e404c87870f061fb440083d70b5a0684371882d0bde184436686ef22e633c45618d3701b63662371c03901321dfc6e98c23188646946f28c4f18aa063c6ee851d082630fa25cc1b7007208b437185ad07ae3e443fe81511ba62afc0a984b8957f11546118c4302b246946198c4f0df611b40c7904b016609dc62a46e3845a0684791823b230e34da1acc0c9246e2f2404b81b70072118c11b8099213a1d247548783096620041eb85ad239e1bbc1ac85950b16361427fcfd91b590d666758d031fb2162467c41b788aa00e40db835909fe02643c387830fda20041eb85ad0dc62afc0af882d0bde485c30886cd0dea1bbc15e82cf1b320cdc3a88a18905b45cc93746e388aa00e427f80990f0620041eb85ad036e4274259835908c61d2475491cf0dea1bbc371815f059e0524866854f20ea33144168f89193541d66f28cc28dc71b8c37786f508aa299c6a087a3105a17bc82385891a7513fe1ac84ff04762afe8b98d3689ff08b41ac845509fe3e442d686131e361bbc11d8a679a7e29963248d4089ff0d6492881b788aa00e41ac8c33047602643c1880107ae16b46f28c550bde485c3088c430dde118c3a48ea918ae1624056cc3f1fb2313a04bc0c9246e2f240db8097020e2bd204bc0c9246e2f240db80ad012e2c140a98f910b5a06848e54097809e025c7ab81510973057c8548cde836f02b401c8ae9184606dc62184b90132427474f877f0f06374c404833b09fe463c61f44b9845a454c22a80390df6068482585ad18aa0f5c89187fc836f06dc87240ad8972329c8d292171d2a10dc8ea80ad14ca08b4083907494cb116c01c8f230b5a0f5c7c8925702be2c42056cae9189e3154056839d075a0ecc3948c570e16295c3a2874b14ca38fc53144b98072118c8fe84b924ba0264533909d0e921e1c3c18b1109661fb4400815f07ae16b48e786cd0dde2afc5a3525d897247f49288097239549460af8c80a3fb2ba487284b922a708ec619515187ae16b4309435982e20e9c12986fb06b206848a991aaa02704e40464e6b847634da332c45d20a9036e15e80da861f0c3c332410780720f04083909c957f1d448fe4a67807242741e0810721c9167e37791ce820f041c04c409780720f0404b453385620a4e16c8292897306848a890a882d7115430991e522a2156204bc959012e041e3c1833b0efe013c06a40c9807208dc0648bc924a23df4083844b0086427425981431eca107410b848b12f227cc21b801704a618444a68100820f00e40838099213a1e1c3bf87830eda374c404880107ae05ac26e8d8d19e237946cb85331ad611a402d855d219e299c02b8f9b0b3a12e2299cfd9082a11ec8bf8d9089bb00e404c8781103a3aa426e916f22ee33ac7ec8cf889bb33cc6b98e1124b905ae0838ca7213a12cc02184631d521d248e786f50dde050c0b58ceb0b2a36120b5c065082a) (q (ReplayFast.packedGroup 6 0x9440bf42cb85fe0b2a274c43709d2232a0dec1bd0f05023e65386bf011e1f1c147817d0802119c5678b5f00aa46547c78ba10ef20cec22a87ff103e441c3248e1109662eb48038ba48f8f023c5c044398dde11548e790230c21023e35f808f132a020c200817d10aa119c5a18b370c9208dc5a384390f8d26560418401007e0f0c02a900920621e043ff8f0d220e0f5c3bb833b0b6e202440f8767239a3844086c10d105d023e35f817d011e2c1247dc5ad239d023e0be803f079e0f9c20f82370802427404c84b3011d1afe35f88e5194e265447d8995170200c404c87870efe1db440489411d1d2656202803100aa119c4ca822d046e08e45d48b5f1f1e0cec40f886b0c922e845d684cd0dde47948784995880a015423389950c8a2ea45af8f8f0676207c435864917422eb44cbc4cd0dde43c48e785272331265620284670786408404c90090c8a1dfc32488091d1e187c3d285171896315c62984cd21e1256637786129283189c7d748e582fa2bd2433cfb31f2e1b8a35fc6bf194e2e446738405201230da24dc405201109d62028d5084e30154201803f08ce0f0c30e82370bd2427404c87870efe1e0c3b688090f4a1d9c19d880123d246b487f91cd0936043403b83d704ea09c435c85cb025a16dc6f3479998c634dc29880d1173a0154201803f078605644ac905f1f221dfc3c18809067616dc8e680770932437c094882b0f321d9a416c9ed2266265a36dc2bd135644cc4ca46bf82fa2c6a31fc24b171517e636b854a8a9f16942fc451f8d2e0b3a1c2c3851c691066022841b11c10afe1ff913482fb05f483f8cc2833708dc04c417d82fa017c0cd841b12f105f602f817d23b6066c13fc0450836051a0bec17d0336386c1288edb1d6605fa0becb71046e2dc420c819b04fe017c05c8e19086e10d4214804508363acc1f086bf07be0ddc1bf84c7198230140be8fc71352183c365427f80be09ec13f804508360afa20cc19b24ce011420c863e857f04e4043419b80ba323a070c03b02aa0af4070414d857a07a2093c15f057a371c04e408184a2049a02ec03f010201740cd907f029a081c6d985b51c0a20143de823903cd0206040805f057d05367fb808080bb017428f86450102153c8938ec908ee0534892454f9c0a1ff40408dc307823fdc10b8ff31b1a3edc6c8414d84fe053215fc3ff12f1020602e804100be41fc15f854f07fe022404087290db6365a394c4011b051556704910a8a9f15542a78555057e0174020907f08520294116825118aa16d46ff82bd1a7d155615f819b20fe36ca15fc05d0082017c15f83ff0112155436dd125054e449a2aac19b057e0174020805f07fe0224040926721d10afe02e82bf224a449c153841d1cf90afe28f8645057e153e9168e60857f17842da805d008200fc2148481014a08b41288867188634dc6c886d7057d147e0cd8cc0857f3814402876d0ffa17842da846b007e0f0470382390a421e9483286271bfe190c433851f06520f1415f86da851f19145d441bd90020f6202ec05d16e1066e02e8197a0fa2dc2091d1330119017602e819b246d033630b86130be2170a05bc15b196501768da819b10aa330402e80b70246033405b805d1d26085c83f8e551a6e39ac84c8d9700720f0493540cd816e0174066812382d23ad2066c0b700ba3a4c10b9099019a08dc72a907f131e368c69f8dab231236da066ce93042a085c47282ae816f08dc6538c1300ba41fc0cd8123016e0e9c1298e471b4601740a4803903ae054404e87870eda0a3a05bc0cd033601740a481bd00be476c72a8039012a41fc3949253013a1e0c40083d70b5a02dc05d882d017102de0cd812320fe00e4929809d0f0620041eb8da307aa12cc2d6805d032e11540a491e100be476c72a819b0126473c37a855503ae25042a780b68aab0eb40e38e3f0aaa143c29384f6905b20b4791472987661ca2157c1491dad0a3e7d7826522420aba066c05d0292033476b898e819b01740a481bd00be476c72a809520fe0a3c394898e816f09ec05b80cd042e3c7a066cf170572004c0664941856e085c10a89412372143a4c7c64919891ca60eb8f2f03063cd428290f0851f017c8ed8e5520fe0eb41d981c7058e1ca41478c8102be0af453d46198a9e186243dc3b303ad20b615481d4897305dc7cc405d89720174132819b10aa41fc11b803901321e1c3b68faf1b65137601c87ff22a112e611b805d04fe09ec0cd882d09023fc44c782530972137443d8ff6931f017413d907f037a10542ed882d09023fc4633827f033601c44c7887d1fed263e01c8095052a47b40bd809d0f0620041eb83d513520a9c34289a7137607c43e289bd03be3dbc4d5493788aa3a6a416cc67037a066c83f84150ff6329c3a485910b16366c3e3c039213a02643a484b30f06162c2ca880107ae18362d691cf0dde36b226ec095180a05f44d444b988aa149437d91de8873149422a84b885fb094c89741318dde1d82066c455088a18348ef4083887241aa02ec23700be3864240845b0336215402e898f1b29017646181bd05fa020c10b805f1c3201742408437086a10a422d819b18ce033412981eb194e1d244b884dc819b010c01c8095213a0264259878310020f5c2d68611129a040407f8131019a060427b848b1c7e143a0f5c25303d5122e26890f085fb) (ReplayFast.packedGroup 6 0x3f2c14a9139090a034485489e9054e0ab42828a0f14760b9c8588a5d0c4e426452d90e322ce216c42c868910de1a1c32d8659071616d467350b1861607ec20e821ca1533dbc510909f83be296c84cc48d077d1ede01887b69f530f1c7f68fa895cb1134572508d8a3a403c33250878bde11fc7b1508588a245f283fc371076d41d68d885149f5f01547d74f2da12a262e21f898692f708e476a49738ffe3ab248dc44b109917fe28c846d0bfd06f612681bc9233133c7d94397a13e196a1c9c37d1e590b461cb82d10725245e48b898b12e615ac48c4917922e25ec2b2891aa0df08e469e506780ca103c0228f05011213f46de925aa0ab016c7cd8dd310360ffc708503f9c22403c7cd50318786015420291a89bdf00c41078dee811701142078065011530c60ad815318613d4e22a8f528c170ca4305408f835a023a0cec479033940a63299206a03749048fa44e3838e138a67ec59119f93d9e1e18f669bdb08bc6f65013889a376a735c44921a917ae22c8e6a878b17ac1e24fd188f23f42804c08320613b8e1198ee29adb04ac7cc47b79e4e1edc6b64fe19fc244ac3bf903ea00f063c8ac50058a4a414a7fccdd3101248127fbc41512f13fd62b28d3a820b016c38c847f0c7a18dc13285c902093fce2368dd30f4a001c7cd4f5b9da23dca1d8c3b11eb53fc61d987609d5310047544e45806239127f7c3d71086151a6b6cd6d041e08bc1ff8ff903cd3d8644f806b1ec13c2e019833b10023c2c84d4fcd913e02f48144faf88ba101480d45bf8ce216fa4a3c94705113a0631b89471d013a8621b8610891b012c7504447888e12327a2c41722e93bc60228f449da3003c7784e0d82c238347684fa18226433a560c7350e761cc456041bd807206f404e4f1180723c441ec47d384ce1f4c88a4ea1882e3a827ccc1571f4105ce0b9910c9f2f016c7e1448d882e1232750c4d51d411c2e03784da8b1b163438589cd217e295a317c62f0406136a7c8d1d102b63f0c42380010f1240723fcc1530ff223b27a9c6ef0ab13d260c785830a32151441e88471ba61ed4059829d03813cd627e8f0481ab00bc06a4543a1c6184425985429e6300b48204f1f85063b4a766c5a307f13b260228ecb07be1a642d285be9d8f168c7894ebb848e099c8b04e478be610dc032917d1c8e12941fb4eb5878e002c00a8f489d37095c85d4e93a37a184273ec82700163efa736c52b0a5a10fc23f87192096185431b86e91fdd39ae12b86f1209516a60ff85a90bb1205e04d87870f0a21a47048ecd0c11167611792268953167440b4117822a045c05d41198a0a421a077c11901de12a2730c64f1a81391e7e3919a9c6b0f1c227904690af38641bd80ba8f571eac42b8b808f571eac5d0815318951eae0ab87aa9be71154377904a99bb059c7c543a588fa33720d8c02d080a06c411683a49bd3101422e90209bcf11348b5411b895a046c0674de188ee12426eec04f22d93766035847d07f1371e2298e229b3f373c7d74d6d841e35b26cac463110d017602e80969adb013c6ec909a99071bec91d4c6388b2388a624c16d221931161188de4988717bc22a9046984308640424c0582fa179a5eec6f104b12f462c19190971701ac8e14b6b8e561d6a561c0391f2202640a890848fa71f4c1524abf8b2200f48ca84bb084241ba558c40721c92abe22e908c94f701040524a438082464a503c05b1de926ee6e7920893630ca4832481189aa43b2143c81d20ce206a0d8c463005a10141438811091206c4709414d807605324cdc4530d7f386c76d8f090d7d2656802877e91cb01247df48a78dae44a2408c02d08c61dfc3c18dd306763fd23f2c407012d1f8e3c087ff0efa3c323ccc4551f111c1e14184830bde18ea35cc2e70d070c7c453838e8c171a0c5b345f9944e286418f8a34847708ec798455b880e2152291c15d0bf1136e2d385d6899320443f1448b880e21545b844679c3e3cba115cc67011f023c47240c78fca148a047c08f018e011c7e584db194d031e0478467194e10140638b71204232c426d8093091605641158c808917101423383c31c2619243bf8781101220747478e110c3e1e9428b84c9091636b226dc6451981132604984c8851f08d411340c7818e323a138c1290ed108ae22883c702ee1bec47b84db1ade182c21a855a818f023c063822b0103011c040422b818e17a4201808f08ce0f0c653827104a60a3c115899517410a3e019817708aa1bec8a887fd0f4a145c2ac4271932a0a3a063c08f018e329c0238fcb1b8617a4233822b0c8a3682063c0c704e2265435c42718bd2119c1e18d3716d639ac7a9877f0f0620243d2833b1002146c13846b98bd2119c5d0822b880608ac43540c78a621ae45b88237018d132624084c88d731e6404744c98a4a115426884c91f661bd473640c78066100c04c87812061023e6338ca7011e05f493388e5018e1ae46298f37186d1ae620283e70d7241ec3838e1b04aa3302383c41f1ac234bc12a823513e5031e6098031080a015409587071f1e42e43bc8777067616dc2d88809103e3a3c70886270c3e031a465c2511c351ae6202805508ce3e3c3bc87770676202440f8e8f10d617a431387c9044e08b470d8c8a8457207440d88cb103d031e3e483c31ece08ac3b386b9018d232e3ff833b1bd11f1e76d8e1b0d7f))) (q (q (ReplayFast.packedGroup 6 0x2c6a511c02d1d3d287e2a0853f148d28763228da2942b285450e8a8f0ad62a6a50ec5670aca2a4a50aca6b14d2158c53840b980d209ec05c4a11941e26dc29d89b2941f26fc525853d14a91a9608782f70d49283653b8a790a7629d20fcc0f5230907d60fc81f49417052420d808c940f01940a48ec2940714642c185aa8c6b18d41ef49eb811a3b447518f5a93a705240328415212527262fb8444938f3f144d1c18f0a32118c2c8878d1096468405949a18bfa224a452c46d1fc122660c79016911337547cd487780723de47cd487388d2433c08284e1087e3bf206dc52501b521c630f90fe90c7025c5c7483f80663dec726480388ee461a26cd01f02b61362043c48300be02f4043808910ae045c8a247f788c61ff44008dd31012207c28e90cf0aca12221e9c53b07a507d60fa80288fb719e435146298c521cd41b586a3113a1c4235bc6c30e451aae2f2911c8d073a5c31e467d88aa149437790f30ab212cc0a8919e8cbb11e4413840d1d6a01bc26d8ee6837b16d40de465b87823eda2d5c4bb212113be36a8d2c852307dc148449588022152238c093090638020eac06d10ed066676f81991dbe05240ea8e1d073a021c277887c88b710bc81540ed9a3e083c59b40e9892a03a422d86d72272011c7e58dc3089a372c11685ab1bce32bc0768de1178903b6236818f092211d42388cb501da325a32cc5e91f91116e24a80471f96370c22680e92272372c2d58491045a11dc239845b1976063c5e5445b88e211dc23a845b193a331c5e580ed8bd203b22d5cc690dae319224ac0811901104e16d82df0771102e3338e2a872f19c4336852e872716d467f437d9c0a0d9c40184251cb50d9e01f8dfc86bb0dcc426872a85cf199c33685c483db009c0ec86710cda16ac93440f9831e32e2076c277140d03a622680471b96370c0408fcb01a20244074831901da03e414a87030e5a0b9c382822d06ce0a9c0f642e78d261a2c2058a2d14b20886173839683db1c0c0f686bb0d6219b41ae872d090a088424a88e90d7a11d4238839284431aec358866d090a22fc50886bd044211c41be435d86b60d7450143938e5a12141be8221142228c4313831f1a7d0df61be849512d2282a1bec96914bd07b635d86b1129e1c0c3968485140207b4511835d08250d9e1c087030e5a0a5415b839308161c141b3835b0cb23dbc1be465991c6287c35e894d05b20b5c6fc440b8d161a5c50f43938e061cb417383930e0a1a4c3458a2d14b20e5e1c7831f0d561a1a1c9c2e704ca1c0c3968367071e0c7c3fb8d3d0fb61a1c7ee85e51c1e218a1b3c6bb0d6219b43968485118a28c435e836108ea23bc51582218c4a104a07cc0ed0702370c04080471f961c0c396844d06320a54068809101f20adc1b3822113b6077c7168a2886cf0c64179838106ce0d6c1b08a1314621a5c35d870486cf1c0c396848506ce0df438286750cd21a8c44488730cb6124430e847308e20e4c6df91ba86fb2304242866d0d621aec35e8a2308ea11c42098dbf0c4a28721b3c69f0e061a5c38286bb0ec50886179867d0d0507b65008629144503e604080ed1b86011c7e5869f07021c0c2268de70922124c23a8f2f083a38a2076cdc30102011c7e587030e5a113418c8dcb052a121407c82a7055a253c5028a25142a07b451c82ed1faa03b44448a3710e6196c30e849108e208820f6c3630e061cb424287530cb228f207ccdc30102011c7e587030632372c24281ed01f20b9417b82e9129a287c3ac8a1483db1c0c396829513ba276c3aa82a913d6275c1b3865881f3370c04080471f961c0c396844d0632028c14a9139090a07b451282b7072e28e407c888910e61d8c32d837d0c3a379c79740f99faa1a8c50a867b01f228ca1cbc7030e5a11342428753147a379c2488a35107e11d423b84710cda06946df89c9146e2264312840a83db370c04080471f961c0c396844d0632372c89c87550552457c3ac8de7092211d423b81a503da27445318a0d14a618a42b38cbc83db379c2269139092211dc0d281ed1406271c5048a011422226444e8fd483db0a5424281ed1462284c31483971fa907b66f3844d2272124423b81a509260a54242836303de07b432cc6b7092b18a4209c70d0817196c43988a483db27545118fd51102171c084810f1346140452840e98cb22984023844d0146372c14a80e913d20a9c1568a0f14760bcc3a6848501da29740fd81ed111221cc32d861d2202176a0f6c6a31faa19ec51080f9149503b60f9862703d903a6249865914c2011c22680a31b9602047e582952272121404882f701d229740f880ed0552283c31381ed0e9629520f6c65b10e2217444285cd0cba1a8a076c65914c228ec3a68765198903a60f68fbb05ee081c4738295090a102c20982e105b20b741028203062603a40148a0f056e125451789a101da0d8c1dc81a314421cb44e98feb1fa9104e20985d88817239c20583f3077e00a452d80ed03be2882209c8e70cd2168c52d81df144203b4164802905f60fcc51d874d202507b61ff8295090a07b40f78a0f055228ec3a6820b2026104c2058b431c0e2c6a809c7d70bb6296c30e8397229d1966023844d1b9602047e58f6f14421964809909f13d20a9c84c848f141e296c3e88471044229743138db310b716d46b1465981023dbc51080471b96) (ReplayFast.packedGroup 6 0x48e40d4806906e2140c09f80b9073e0724240857908761662165c07f05fe38ea0e4c3730eae0ef203fd0ab00fd04ce3a089f880ff14fc03f82cb01ea0f8c00c81c902660d0c1a28347014215045b4853d0e1e181c5b9454180320d1429f8347137229242a08a5a8a7f0b2c07a8019039219e41a1834501422db2165c019068a0d1c2b582ca8a0308cc71742cb8a0208e400c81c900fe19e41a1834516da3b6c165450180fe19e4099801906860d141a3853f0c36140429e82ca8c37072403f8679026600641a2834721da186a280c3a7068a0d1c2b585008c3715ac5d1453f839204cc00c8343068a0bfc0a78b7300820282280c22f1a4102de05b8c68898708fc6d04245880621520e4c1c900320d0c1a28339068e0c7411b853d13fa27ec4ff89f90e821cbc8aa861a8393006417f81c9048a053c1d58732859727cc4fd89f507a2322a122c019068e0d1403f856b0a0619e409983430672034407a83e3046e27cc4fb89fb13fe27bc4fa89f9093219fc35a83d10986356441285af0fb9072617f86910d4901fe2858019068a0d1c2b5807e8173091405c407f803207241d3807f0a0200641d382ff06860d141cc867902660ce41a3831d2472028412287cd046e08e45d142458352069c24091e2839300641a38501068a15ac0e48a370cf248e41b8857d0595072600c8347068a15ac29f867902660d0c19c831d05fe0b740e4807f077a0284396824513f627fc4fe872f0cfe1ec20e4c2dd00320d1c1a2856b0a7e140433c813306860ce418e82ff03920eac09f8669048a1f364fb89ff13de27f44d489f513f2271435a874120a245948b44669814e0b34214842d089a199c2bd872706ba19a203fc2ff01ea01fc0a7453f8cf200641a283470ad6347a29eca0d0a7e14f455b453f8a8214fc5594245848609145d1453d8a7a2ad2397c9ff13de27f433b8b668e1f292c52d83d114891a960a182cc8d0b08c4717467980320d141a390ab0aad04ce00c834706860d148558133196215ae2b58a108b3708bc5c2459985ba024c0fe8e1885970d746cd40f3917e0a6c45b401980320bfc07982dd14d60ed210fc32d16cd07164288598836f21442cd40f38032087c47e82cb0cf203cc0e281b7117a26cc33d89bc85971d64165437586ea435233cc67901e607140db923906e228dc41989b70f9a25344d64679836e03cc0e289bc843f03cc0e281b724720dc451b8833117a0bfc7fe8f6f0cf22a045368a9f15122a7454a8567043e175233ccf6f01e607140db923906e228dc41988bd0cf21a1451986a50e5d1a1645e81b701e607147b7870f0cf319e43428a8a8e1f22f44198a3724720dc40db80f3038a3dbc38789ad0f9a26f44a6c5d513811c3e54386850f9a1c3a397caa313aa2a6455085d58e6e1752373cd09046634f2352c9c10e5e26f2165c13f0775087e33d8681154107160e5915c81e729dc0798dc3059503ce17f894d003203cc53583ba81e744cc0a182ff0032087c91c83a1226603d40db8371146e0e044e581c501e60dd405141c585fe22f407986e7024a3884352850b0389275654c8a6f0ace2a8a352c125038a140451c8a151b3636a436b8aa114de29cc54886a51519071686281c493970bfc7fe40f381e605fa44ec5870b0633423e6c9b7134a159c4e0470f952e29fc54d85d58d42116e44e870e838b34bc6738d5d1aae07146b041f988b218420dbc15103f228dc00c88bd14d60eec2ea8b630aae116c75e86ef0c7a06dc3e689cb0c8e2d940ac8c5c93972dd40ac8c6a8f9b34243238c848dcf3ff487146699b16194c6ce45d5a266370c5358a468ad7054450f8a0e86eb10a4216857e86bb15ac1ae89d50ac6272a1aec5650ace29420fcc36f2471006600c842d1452140421485d5035215ec215843105fe0dd4285842f06ba0b7489982c922be07e409f866721b61d6c3e6872a8bab00641ba84291c320dbc13d9238873f0724373437585fe0b241008667226604fc8af8a290a16140400c842f085a10a41ae82dd040a01a486d863b03521d6c2bd872a86bb457c514850b0a020064216842914ee294c51b8e1f0af229641ba8a151b5908061b78201247106a60e481a880330bfc1648a791c3e0e7c3339133117a3ff4767915f1ede28a428081430eb6006439581ff06ba107a0ffc06f08f6486a00cd13305fe0b243348a79073e387c8af8f6f14521d6c38c85011c7a07fc0a188bd1ffa3b3c00c8a3122d6107a00cc01922d6107c23c83fc83ff07fc51885d494f344cc8af8f6f14ee294c51483750a0204fc86d837314b228542be8dac94ef03cc8994a7582fa2d4c02e8be294e3056463041b7836e2dca529ca5314d704fc8994a69827e24ba529ca4714a6054445e855694a70bfc4a6492f925e30cc5c781611a7118fe6b0824d0c7d28a645e8a290d2e44cc079855714a529867378d3694a744cc09f8a4714521a6c45e913301ea03cc1f18a52949b025c5b8456b94ae29342b589cc94bf34f47308d3694bb2dc4640815918cd296652c87450e622a6a52ccaa10e962a62523cc81148e319a529d0c5191d28a617f82c884eb406c51482751a91291e0ae8cb09477185c8f29036947315f450a8d3a946f0dcc91c492f946e24bc5ab4a3782be24c2519ca7f15061cdc5424a3185fe0f247ce81f8945f150429f896c9457025c5f14a29a036)) (q (ReplayFast.packedGroup 6 0xe9c13046d38e8a263219ac3350daa1b4c59c84031ae90cd669e8d370da210042038b2286570e9c4c48f6f0656072c3ee843b0856004c012890086570e9c3a3843d0856185c4c48f6f066a0c5c21d855901f60caa480c1010aa6060a19ac92b128a0ccc837432b865641bc497890086570cac480832d12410cae19a832b1209142628488c8931333143a0c8e30e8229fa0fac43d08760db40fa4747998a1cc439c89888a131424662473f87a226022e2c93b01be25b2284c7470ea22622165c3cd078e1a342e2410388761a3c16540fb998a004c01280fb0206142439f4a91887a10cc1b78c1e951f10ac00980a2951b35843278d5095170f1c1df4a599e2e2962544ca891a0e0e3466d4a8987120e2c6664a878d761e8a542c3cd078e1a342e149938a1602124c2c3c7191d259e21e842b1c7e1abc34686108e7f259c4c2873f1311259e3a2874b132525864b0874512cd2a0e0c78f94846308c401c82671f052a06234800094ff009c009801b004a235253cc69911a129ce6e988091571177602d887683f707ec2ee462591be18944744a6f8856004c052491f86420c7c48f494f929e04024e0c43d0856094c4e04a6d841e40c2535c3c70792296613a91e693931204049852d1391028622880a094a710bc7644a51889e133486c4a4b8b1e4982232c46500b6063c0578f9f1ced28de32a8bac93d728dc4f5815902ba05545ae4a2b84061f5c31b44b18016003c27584b1086a0fda2edca2b17b117664e2845107c1169e2ec85db0b4e1c8423f863c94930ab4046420580ca08142ec4a4588da3b8a444c88911d928ee35d868b0ea61bfa51cc5511e0d28de60d89eb16b2058c5bf4a298d821c124f5c9eb186228a45c649eb98362de21bbc7590cd10d061bb834091eb0d444a747db808627aa3d3c1cb1ccd1e8618182ad07690e56179839511ea1f6a351c4cd0aad197e20d8d1689cb0be439b810b22c61e9c3d687a1111a139432f86a2906b3e741fe47dd8d1e19a2273c2d5106a139a060cfad0181199e3ee86670cd10d96084836494670bec1a183b6840718dc101863c946346f481e4a2982ae05745ad4a1f806e092404c462388a20f7a2d4c5a90bb20f3401446218a32118c2c889a32112188c31080b3228e15c250ac4491c6d000612382671d76179400082271b9e4452342d13916e114063428501175128463248ca0941f00e487e4a0d899a48ea4ffc4150ba244b24feceb3191d27ee8b98af48dc747bc8f884c50dc527de3278cc493eb194c64849f38c8a327a4eac6451925272e2038c8e86130c241858512820f041c07e49c59fda421a4e0c9b70c2d26f636e86e90f4526de37286f70f4526d620380331ff526ce20388251e5126a610780310d49269622e840510d5266635e8e569317185c30a86cd0b5a3fba4b8c0390df625c4308822d1ef918ae0f9862b1b71218e4318d2e929b118c057900f22dd02c6403877d0ffa374c058484189760f042a2883d10821e9440085df1e323ac23efce5d0fbe40e42a340a984aa02a248bc519053120862c185191041241e13b82391f81227623f87fd13161ec2428c5e1047e09dc926800101ea3f72419c2650e1218f2417c4051ea91e2e13b90b30f16367a412c04f08c600cc203917a8feb101c8bb88090fe91f763ab87248f9b0d241dc47b1880242543fe478f9d06154a3c5c407009e3c2c3c790b28e5f215c0d3472780663b8484d470f80de174c1fc46cb88e214a42938fc71d711aae2d68f3e8d4b013c84d878b1bed19e62f791d48cd30c1c35746358a5a15e230dc755068e0eda166c69106020b32090c121215d181e1a38759076d0d061a083148b8f1adc48a86168b3708d48d6459982f244322bdc3b31d2115ae12a8f228a83374c4bf453f8bc211bc3bd423d847a16d42f28e0506ce37fc40283290d55140e11b8de4886309dc01b823724990f664c3877e868b14642c18f0e867304ac15e899885ff14143b2426d882e124a0fec40d1bb1053e7b68dcf1e4904ce2c391a281ef37b43b6879304d903d66e790b280a70c7c02940eb82da3b6a05cc3690212171a050c5bb1f5101fe02790b8803319e40fe801906860d141a382ff00fe053c07a80f7014215ac5b682ff00320d1c1a28343017219e403f81fd029e03ac1d480f70ad608dc0998cb6843f46bc8c340eb80320d0c1a281fd05fe01fc0a780f5014203dc33c80b906720d1c2b580eb13ea26a44ff89ef13fa04cc33d87b1043d04ce4ff813313f901fe03f82ff027e38ea1cfccd5113a334a1aec3c7079a170a173c0391c860f62165c3cb078e10ac2ac84de83fb01fc17f81431c7507d636587a2819b03341df41a98c6a170a075c2370b3502e600c82cb01ee0d141a3856b059603ac07a82ff017206a400c8347068601fc34d82cb01ee03ac281839f027e0d142ab80f50a160bfc0fe8429086210b42bd8caf06ba28dc0e481f5056508062018d7083fb0d1c34d834314760f7c1df41a9835200641a3834300fe1a6c16580f701d6140c1cf813f068a155c07a850b05fe0dbc0fe84311c7a241c7428caf14760f7c48b82e70eae1c9a0d4c019059603dc28181a9040203441a28347134a26cc4df89b5136e043c2b28681105d080600c8347068a0b2c07b856a83fb0dbc10081fc873f0f1c1e6842b147617120d4c2cb01d603d417f80b986e2) (ReplayFast.packedGroup 6 0x331439c88d883b700640ed869503972a1c474410391b2040c0e58019069a076c2a881808207072c00c834d0856004c05281031b86076c4788695041a46fc0fd88e8841b1d5437e83ba83f71ce446080f3118a116c0a041db81f62342081c0fb0032234434a81028397071c0e581ad00320d3407d88d114fe22a445988f10d2a040c08488c101a20bac09787ad111a0504396873914721aec4744141803233147ea875911c5040e1e383cb0aa2137a07dc019079a009c00983cb0036009407d8cc502061aec46a874b0ce604d634588e2820723a407d88d9198a006439b837711c503ee07d8019004e004c00d80250eaa1d6447488d511c60bdc33d80f30c52175445f88c506de0cf2079c0f307a503ee00c83cd078e009c009801b004a22dc07d851b03f623a431281030e5a1d6446a88e30cf61a8444088591c9204d446e8693137a16f209ac1fb11be006428d88e9003610cc3158db9117e0b4c155836f05221c4407980ba8207006466287351292238a07dc8b7073e2a4407d8303003210f41e6801b08660f243aa9049077a40544af870e81f710f41e6843307920aac38740f38abe158c34f88d28033491c53580190a12040c1d78764803310ac21e814100320d0c30b80f303b6239c1858c788033006492380fa8033050417d81db076a0b7c00c82a681f7040c0a08a6b0026006c0428135003103ce08188b711ce03ec396814102060a8c17d81db087a10ec2158013003603cc14f836f11760d0c7fe86110c0223741898d3d0cfe231419686b5115e29fc47884e30f4e234445980851152154c29d82f516721b64106836511350c1601c8fb48283159c2cb814102060a8c009801b0e7e021418285a903b60d241da836f01e50d261a4848e8283040c009801b0e7e021404485a9087610ac051814102861eac45745a9878e004c00d83c9248e29622cbc1db18ed123e21e842b0c2e2a2a153c1030856004c00d8433010a0a9c2478a6a8acf040c45b88c103be23721e9c56711650e7e21e80130042006c21980250792080c2d48636854722dc15188c88617181445d4103873e239c07d810306161d92081c10303ee076c10c439f820607dc0ed8f8086bb34f41208b88820710cc21e81030c7a07ec47388e9117e237c39886b311462174442916711ba2a144718fd511821a6c1ae410382060f341e583730a121c5c339871b11ce199c45f410383b6239c07d81030eae03ec39684330036386421d83c7004e004c01288bf11aa238c33b868f03f60e7c46f855f0e2a189c0f986a11102220c4458859102a214c8b385cd0b9e23743308597090e2ff46b190290f620f4c36c459781f61cb41e683cb0b2e19cc29d8a788d1f10f41e6843307921c3a1cfc67701f61cb41e3872b03f6237c350888110b2459c8de88dc83f70f341e481fa8207239c0ed843d004e004c00d8433004a232445f829d073e1a3c081863b11be491c46a86271a3a162c693470f92d218ea347c0fb079a0f2c347439f917e239c07d83cd07960e7c347c7190e2a19cc333c8c9053a03ec0ed843b0856009c009801b004a1d9446a81030d1e237c2a988d10c4e14ec691439f917e232414e80fb0866006c0ed843d087610ac0138013004a0e7c92388d5020618ec46f8f2b0c4e231468e8d270646160c68486671a450e7e92381db078e33341e48ccf087610ac0138013003600946688401119a1d9446a85050aa60e7a34fc3cb0792047c27b41bb804e004c00d8025119223540dd88a8854f0f1c1e4870e83b71cfc923817d03b60f241e6896911ce10f421583c700261a7c15388bb014a185c3028d61175243a404b469f91be10f41e3801308660f2445f863b0c4e358c6cb8729012e2eac7e583bf1b66180630088dc83b7076c3a088e2875f004c00d83ae83b7239c0ed80fb0d3e1d920edc74103b6238a3a0c0130036491c53583af932602220edc0fb075e0ea445b82950cee076c15488bf03de1f14038873fa48e29aa0edc8b71176076c0ee88c11ffa2372387d247083d0cd62938334824f00ec09346d3887e40d2337c4032011199e0b886f28c370dcc30d46078602181a2e2c2532299112e225910086571494195455980720f5a2a1c47b13fd0dde34583768a4311ec387451b86e6488207dc6cd01f51086210851a8a1711642a1410588d20412274c4351d3111263168fd0877310bc723439b885a39b219ac66f09d1049e12481268657112490542ad82ae2afa0fac46b0a4107263948d9682070f341e4896881f733143a085090fba3314081896101f6142418387470da607241b983b913820b2c4c28cc50e8a1cfc4b641038a16141466281030e661d1449d4103857603ec2848307198a1d1c36981c906e60ee44e0843b0856004c012855302021d144b688f901ba312c517890b0f9a040c16581e1130103ee28489890e8e10ec1e58433079203ec16f837306e20db40fa839b131a252c48e857f0d2213dc4a2897d06523fd207dc2ad01f629bc6628103087a10ac30b850082071d1449240fb855a262418383b7087610ac1a48a330ab203ec0818307198a19a44b3868d0e8a242c2e28981145e180462642ad930a33141e3801300360f241d3832b14de2a3c0b78fcb055a072c9238085066a107c4b0432b998a1d1c369839d1312199c4c4843d085610cc1e4832b055218ec3ba86110656))))) (q (q (q (ReplayFast.packedGroup 6 0x193468f410d821a1d9a1bbcee910750db612986e520950d86389876086bf11fc04c8f2d0efd0d761a285fd23010d6e4df851f13550ace14082b3056e0e6413043558836050c76889908027004c4e443538026266208ec0130239048600981208697004c23843498026310a1a3c0131ed10d0e00986bc8683004c823433f8026112219ec013088900a6009802882d705ac116909d15860cc625988fa836b00fc22e83c31bda16743e58517100206d41ea432d846a3b52193c2590c29048e88c812285a7179411a82d286430c9c50b42d1857a106c77582d1142d0b2e2008fdf064208f41654327859e3dbc53b84cf0a290c86200889d1fbd09ae499826b0fb10c2e0a88840860f12ec2a243018bde041217dc6d50b1e1e7486542f98fbe1e3217bc401007e44241eb829b1c810bd600984530d950bce0b18820822f004c2418e5300be01047a680bd0122310c0d382db022e3082176c81d05bf1f246f642d38f7e0532168c4d3059d0b2e3fb8d3a8593094485d42c190161f8c40742b1913a3f3c7d942ab8062207440d881f0ffe0cec06a83d4854f3504151c23501e90a8611a814c853f004c02a84051036207c4c3829f067610d423f86310d7601e410382b10eaa389214fc0551ba62024859921f1d1d0a762928efc83eb03540fa886084f308e42f2827924110a4610789de8183114478d80930506120c38389c50fae0b8416c82dd0181098e0b28ea684bf179443287b90f9218244d881e881eb09dc07a8ed480a70d6c029420d8cd614ba0fdc6dd1e81078628a81c50a25076e377845502d608b48ef8ac3087e1aaa0e5caa515520f4455341c58d323a1a073c4b3222503962af818f0b19000e073800301c906ee2028dee8183069c06041b9959e058457441b7841e34920a0c20f1a2104d674782ef1c99040e0bc86f281fb056c54140fb831e1882079c45d0cca20341f640dd846e2e8a042d177004f196c40d40259ede05a416640218606250c3d0401b80723e0a00cc05b048e21da009c0211192009c009801b004a2354042801902821d3c09a4085998a006404286df0dd61e8a042c0dd01fa009c01280130036235421580a50146006492380f311820d4c47a808514d503ce01088c90ea2331400c801308560294051835501e606e4345810281e70064009842b014a028c1aa80f3063e03ec69b41038042232400c83cd07963424339831f0d82231207ec02111920064009842b01ba02940518355052a3f2c07e8f6f0e0628ec34588c10e5a23a45148705248e0d8446286b1020503760108019079a0f2c06e8295119203f434581b7198a1d4c92388e906c219cc4de86e10d621b04462810311820c0416440fd804e0094009801b11aa008446482950032238c3a78cc50372230434b80fc8373008446488e305e61d3c00c8fd5111a1dcc6e0838f116623141a088af03720cc41684103863e0e3c69b8d3d0fe619148ab40dd8042037446440fb8ca626f469e40f38032231419f829d117d037607d8cc5003226f400c80dd01e60d5413140f381f6331400c83cd0796071437089bd01e61a5c51481ba81e707141e580fb198a00641e686e11a1226f407981ad01ba247c081868b059628a40ed8920820707141e58021198a00641e686e11a12247c4de8763150e1a4c08181db124e072c1af839483b70cbc1ae86031279072e49083411225040e49f832f125103ee0108103119203ec46c410380321a2c0db40f381e6040c0dbc14111b1040e00c83cd0796331437080f300320f341e581030d8219ca081c1b7020606ec0e2c2a1117506ee68488bb064223120dbccc5003226f412f40fd950e1d8a079c0190d1603cc47188d9198a00843a788c881e7037407980190d2e2302079c0190dda061434588e301a2006437486ed0e5a1a4c33a80211faa0bb4441868904c60b040798927065e255a079c1e1117503760108019078e004c01280f30376075c07e81b70d2a1bb434986971efe1ba44f588eb1212243448180dd183a16d461241b781fa008407981d7003222bc1e683cb0dc207ea07ec8d9198a008407981d70032004c01281030e9e06dc07e81350e7a006454387ab122106de66280190d2a0502081c021119103ce0798027004a004c00d88d5020605046628019079a0f2c37041418042232400c873d0395040e01088c900321bb43458cc501f71d3c47140f381e629a445740f396c622ba010c1db01f60064013801300360094468820d035a0a7c01088bd11fa0bec30d88a901a223a40818607076e238c39682f911aa03cc27288d309f2233424381b70d4d040e010829f01f6234445e820d02060dc40e74021853e083400c80fb11a21a5408188af03b610ac00980a3087a0f340138021003610cc01288c1052223540a082a306da3a74462825f064e1b9c45d4141804e0094009801b003203ec46881030d2a083414888d50a6223040d6872d0eaa23a407981c502810a8e14f801901f6234434a81db198a0edc1838a8711c61cdc474429f841a006407d88d10d2a076c21580130206028c1a3834b11760a4437d850085230f1c00983cb004a254426f420d803203ec4688695020622bc0ed842b0026028c106834b117626dc280420d879a0f2c0fd83ba83b710ac0098103014603ec00c83cd0796076c1d983a911a222bc34a81fb8ce61b7c5b141db83b6) (q (ReplayFast.packedGroup 6 0x184c2678365899a033217cc25502263f942af848506ca0be41158bc885f3095417c85951c3634c411a89f886cb1014298845d090a0514244859505f208ac5e642f99a82316c11a82bd025620b214fcc67053e0be468883178c9a358a17cc4571d7213347d9860f1c350a7e02a8405022614947f2855f08ae024429881450cca16540d790f3096613142678439220e3ddc2d68807067a42e43be8481025606ec5d941af806234b46a0864d041e39141208c5b031b1de415e91ea82f31bec12b8e9b00564542089c4570df605e473f406798ce0d9418b806702260be41c7818d053e2b3c20d85e50706294c0d7864f04ca2e9441d8bac853f0a7c5c8438f80ce044c1b282f9120e2eaa1c1c9bb1bbd0d96033811318ce0be418b8b5306ca2b3c0be8653170d0d965a98591090a101402a89a5071e00c440e881b103e2e1c7d787c910120cec115812d02523a3c03c81f104f10c5e033811317410be60338ba90227044c66082f908a6194c35f8c76861f05f463b42f9998232c4633829f191d09ae11782671de5044e633811304d6063457a426b84d62bd214fc5b5062d09ae633859108ba12142028055134a0e3c018881d1036207c4118faf10120cec3da812b025a04a48308079041609ac32287c904f109ae1e18bfb1a52314c1158db30102224469e818702ba00240e084a107061da2089c45d18ce368459b840500aa09ac5f7903f0c8a193c6cd8da31b4a041421f8efd022620e2135cb371b4200c43298d1f00aa101422e83c318ce12141158da3050608e42f281dd1aae386c1288d390c9e36947e682b7040e01e4818877906761f247f1825f103e08a425185af0b66384418741dd879e16d41df841f148106be22e83c30a324004927418d934a206c6e98ddf10123a3c0f9840508ba418440f833b103a39748068189031a016c81f85910062426c7c98211035e20da089c4e1030e4184089851c836704ac44c40c39ffe06cc03f406780ce065c6338cb100ce030c567840500aa269440d88091d1e17240ee8bab0bde1c1c5a9903f130e11fc5d241dd934a206c6e9848504563f4c5a940c388b209540488c670b2211741e180c303ca3c6c2d6831703ba2c6c56b8581138a054459f851905f2493a0eec45904aa3c6c2d6831720961a4c36681e50bde02444d281dd00620a7c40e85810b7239740a8826b073d0c5e200906b007e469a0eec45904aa412c36681e50bde02442c8840500aa269440e881f1cba0cec7c78031053e2ed40b983988187319c06181dd15e90aee1518b1083bb121412a81dd0b2211742028055134a00c47d7881d1036207c09681291cba374c404833b20c201e41058c8f0b0205445e49111207e20da0eec22b024b386c6b140c398ce164424283cf080241ac01f841f103a206c40f87ff06760f5c1ea84b315ea16b4404845904aa11741e180551f5e01e4830812503ba077c2708aad0ece144434880c3207509ae23f8343076d079622c82551ec1051601980550802117440e881b103e1ffc404833b220e0f5c83091971f1e16dc29c40ed870e21b2033c26b07522dc4633845900ce03b412b8a7a81db010422c8091191e106c7758f091d9612cc2d680ed028a17640f282bb1a4a3e5c5ec42bb83ca117465c8f491ba22f7c5dc8845048200ec15e87bd03d107960ab815d18650516020805f2102416a076c0410122347c69c8c4b072a17640aa8bef1b36162c232406798ce019c0b985eb00d216440a283ae80d3347c32a8da480cf319c1de84590122019c0768069079207945868bd9080a015481f83011a4907966338145871e2bd2034c5170a32421c692838f167d019e63383bd0092116404885ef08ba120c1a5851701da16441e4872d10920f341ff886b103a206c72e87b91012142c2d685b9138a28ac1ed88750d8a0c5c7e38497095e291c01485470a8a013403380690d9a1a041f681a705c6412c17286ad045a3b6c0bf80d1028a1304080882b11fe0aec44181e50d4207c44cf8a2d06ca27421e6c5ef21da1f4426984c70b723bbc51543c98b220f241e683af961a30bc01883ae879b0e3c1e5c655168d0f262c8845d10220ffc4358a47103a207c72e833b0a8e0f1c0dd84ef1a110f1e58886d5168d03b659b80ed1a3e34e401881bb04821de43dc81e703c616b415e8f1d18950ef66888d57071e2c6a1dbc47f1bf60cf21dac65518750ebe0958fae875331dc3268cc2871f26943cb81ba85db090415e86d5066d09ae63382ed071e2dc401f85ef0c3a100422c8cb10b2241ac40e881b1cba1ffc1eb83d50b5a07e430a86cd04ae0ebc1d4805b207e09ac4c3847f1a490ebe22c834b1f16145c81243a98d9a02441ccc3990a8e145c19e847f073f224c5e3439982ba2f021cac041010d0e3e1768401079e12141c78b87159e0a4610d841f05210e3e1e78c67090a0e5420f838f155e41ac5748c2f0c66207a1cac03f02e6187420083cf18ce121420f83951a3e2c34684859120d601540ae881d1036207c0798e5d0ffe202419d83d707aa108403c85b7096a151c36784a8872b05cc22c861d08020e3c2c8906b103a207c72e87ff06760f5c1ea8df10b5a09ac5888ad702ba0d2c28b85470d9a42821c7c21b080203b44ef42ed98ce0e3c6618c7705da41aa135d06b103620246e9840100b640fc4a68ddf0aba09ac867438f9b46) (ReplayFast.packedGroup 6 0x1ee49088c7c825b02541f38047025a0ffc0338167035e04ec73187db011a3b440319069010208620d7c3ff090a0f9c4088274825b04b404a83e700ce371c647412d825a02040da81af1b4208f469c412d836a06bc0968da0835f070c24281af036a30145fd865317b2020411e8bde838706bc0da809507ce019c66e842f085204ec0b38f43038634a43228fdf1a56261c3fe41c38c9a194c6d981c30b1e160c6da81051b51070e84681871d1106d60d7809507ce116466e8066835f06bc24283e703ba33020d7c3e7012a318c03340f388fe03ca0c4c52d067905ee11e8be082ab0994447414582fa2f22096c6531a3d04967938c7681e714b42fb833c81e300cc8e440c38126133422785251f6638d472f85f51f7235bc869800f10ce05ea052c23904bd019e5b8806701860292063c26b1e4d030e63380c3018e03c407981178206323a079cdc3080a194c6478049099a434c07990bb04a206d4692833b241903ce2d68c81049600c42028cb91c22097c40e40f18bf6115c04883410bea17dc4a98fb31f72438c64740c7880217ec242803f0b6a472406385e720f6034e11e8d3a818f17ec22b8091068248742ef85f50bee254c8fd8fb314be1b3412583668187319c0618dc3018e330402d809107860d2407883cd249e1e343c887b90f6603cc0c480d281e717ac6f98439132e08b42d68c37029a34ba069c3a901a63acc1e540d3831e162c07980d30082045c58f40d380763a6c07681c10386034c0044117961a48042cc8155161d03ce1da8c2881e302441a48405006232e444c812b186e41548ba40c780b61874200903f018e03c401f85951b52100422b809106820ac490e85f50bee431c4a991fb0dfd031e02d8401207e18740488349018e03c42ca8b3f1b5a41f46f984391a4a08b42d682f6818f0d2402d8401207e18740798c4e8187030c6608bc905ea323a061cc67090a370c06180c703122fec6028af6818f12142f38af5022e2f22061c401079e187422b8531090a01c419b85950b16030c0638bcb113e41ec0058c53083e34f405182bd0641031e048834903ca0f245fc40c38a62187419b858b0b2a0154200809124860d2406187791f1e06ec61640c3807e1ffc88383d709661832052c0c300ce029406389071985031e6338645018d040e7598af4818f0e7c6e18c550bf600c40958faf0b16324c02484cd21a62ff46d5840b0a9e07d2052c0c300ce319c052840100b640fc298845d078600fc2da8fdf100a1ff440087bd0eda374c40482390bca0e0c0f38057219e1d9c0f4906506ce109c139826f09420ba435a80c681e700f402d84011f1e04ac3bc8777217243843ff8ff92145029632284010bf6115c242803f0b6a3f7c8e488050c9e1ef42f38dc3020603cc020817d014a2ef483d822d029a2f82079cdc30b6a2bb45a08b490a4a03cc58982390299040e7ef88070efa20143b68653007e100402a919700f204b4094820b04f1030e0618cc081e7115c08140c380ce049406180f3028a062683e8af4828b0e7c07b83a882270b7c3c640f398ce016c200903f01e641f41e4814520fa016c59f8113057505160788595169103ce6338cc30c9a100402d903f1a4a0a8c0898d0881e3100402d903f007e423433280f30312207440d87ff1ba620241ea83d71bbe433c2d881f301e21ea42e640c3824a319c06181450792330c12a90270062016c0d780491d360a8c64041af880a06bc3248c3a835f04ac4584145880a016c2cc814513520a8c6844145a2f234aa061c40500b614c481f81450cca165406185ad087206bc1c7839903420a9a0d7c40508ae3f941c68113066a15ac0d74125824a2f2c24285e70456331a076c0ed1a5a0e2c68441f588ae02442928481067906d602a840503763e3c6174125853e04941e481b503ea0eba1e6cb3f1d6635721d7c3c9075d07d622e8c67080a01540fa83c90dde115c3268d111d7213342dc85bb0f1d07d61e48d2b1c8a0cec40f81f509110f26377845704aa479430b8331a046154a0dac03f08021bbc22b8c6706620f242c581b51a490f2620086ef08ae199440e87ff07aa12cc2a985171ecd0cc60fa84010dde199440e87ff07aa0cc41eb41f58b1636aa092c29f18ce0e3c0fa8255090a04941dec22b0c922ffa0fad07d0a6212140fa83bd04562b5a1ded07d168907d62428399045607d42ca858b17f107d602a803f080211741e1866501e6207440d881f028a172c3ff88090676472488390610b6e07d21d7c39f0c9a0ea65868eb31a210e7e5a28eb31ac50e3e1cf838f0c920e7e69586551b6d0e6619b83658b2a162c6d8433780620154202845d1f5e03cc332812b103a206c40f81450ffe202419d91c9220e418403c85b710510a7e22b8c67053e0e3419b825507321bbc87983650c250e6683e8457071a0cd42408ad6866f115c1c6852501220cdc87984c51eee0cf42408bd90c9a2ff219bc457071a0cdc19a8481072b2b5c7598be2871b1bd448c4337866e0e342ca838f8c9a34b21c6c03f0802115c332881d0f921ffc1ea84b31f661bd419a84811bda2efa19bc401066e207433285951b6d0cde01f81131fca115c3f587ff07aa12cc49b8fb302a21b3437a833509022f6c5de8be1057a090419b838d18050cd6292845701220cf417cc3351eed0a7e22b8c67053e095417c86ef21e6))) (q (q (ReplayFast.packedGroup 6 0x323c026806704d601547ae8077040e082c404845d20c2042c87f85c90bf60a544cb816b05e618742f7870710622fcc1868e3485e70a148178dad05a319246d5428597fe19245fe416b9012117483090ff05a205aa135ceb3072a40bc4cb83cd0b122d1a0afcc8f009a10140af82491d6613346418b1082bf323c1ff8405009a00dc04c87870f7a23dc22a8eb3099a2ba464183dd162205362d6814c809b019c0af804d046e019c0818055006e02643c1833b00ee11743bf880907d6042c27083ed0f0e1db47ae820b04221e2414a81ad021e15dc142861d05a209e413542d18b9211741e185610ef6177c75b8bc8850b015422e803701321dfc40483eb09c206b4087857702d609ac3228bfd130636aa135cbfb130636a20b5c05508ba20241f585610196330a026c037007612146b0824d208619143bf8d63151a374c4048d6502d62f8c53a889f1e3e2c6c026826a82d711742bb851d06be433c2b28d5c82bf101408b4003857a057c001410f806e117404c85770efe29cc6e988090a3a433c2b2810e81970f0c179406798ee04b40b582d10c9a019c20083cf090a0f9c417914104861e0484e8ea9103a12cc32a9243168a107c56b8b37168e41ac2d0917718ce2ba459f813f019606bc28a86ad05090b46033816b08ba1004121874905a21004754845d0e922f2472a8cb10b0632e20b5c64d00ce100401d82430ed619542d6924308aa05ac0ed86fb1b6e17bc193406780ce31da179c7a5101221c2033c2f322821e1c3b68ded00ce330a179c067007619345d542df8f024072043c5ef1e7d019e647812d00ce021c63b8eb3105e2bd20dcc59f168d021e0438c7681b3491441d408781b22f2420d8045010d0366329882f0076117456b8b37168606e41ff80d88373024c2f784831ec645043c0881d048600dc2bb91770b1e2cfc5a389c507362f7485040d9812617bc2418f630a2e114441791410f0a382401d8fa703722ba406c8b3f138a0f742598f330a91036604985ef09063d8c28b845122821e0440e877f10261e1c3de8243006e11741e183e70b062f448bb84b307ba16b451587090ada0fa40f480d91e710b466338591196109ae1038f5c84b70c34696406780ce31da0f2c1651f6106be2f7883a80cf019c096c03b16e104961d5825881cf16b407340679ea2450201dc03b035e00ec1ff9175196202541f3803b00ce0ffc0968125035e3cdc3e890ed198203ac34c82cf1e6e304c71688a719010496092803b035f10046474125824a02541f3803b00ce07941ff804911c22f22092c09507ce00ec03381e51c3608b41ff87d108a63e2c0b685ad04d6320409281af0f19079601d81c3880a2bd20dacc5920fa2bb2063c4bb05e500ee06381b50076070c0f2907b1c4e0a4412d42cb990a08f46494291a0f6393c713800b113e2f0411e8bc2838717ec92140c7818e06d401d809507ce019c83d8e270386096e4ea81dd8c8a08f464241c3818e0f9c04a80670076389c83d81b50596323a0ddc23d181106d6063803b012a0f9c0339019198106be3dc814c818f031c63b41958bf60772063c3e70386194c660803b02de031c6608195007606d47288c490056430c116826b0376083c3bc87b90ffe06bc536921307a906d60ca91791791065601d8e6915e9031e2c08eb90c1e1a8a01dccb1012a0f9c03381950076012488d8c81032a00ec02480c7198209ac76d815108a61b5c16986450c9e16b41f284b31042131c2698cc3198a32e473c902f020a2f220cac195191d031e01d81951e6e323a01dcc77018e02541f38067032a00ec647818d88322f2201dc09507ce019c1358195036a00ec0758e1b045a2bd414f8c81031a06ea0dac3e7090a0a4458d40c7812a0f9c0338195018e096c4fa40c784d606540968459036a01047c5919302a2031c1688c80818f193463e8c931e4e031c6e9842510360bec8bb8c95060232320dac195036a1edc57a4009807600220dac0ab036a2c6a12dc0eb04b5065604a83e7032a019a12fc17f014506560ca8cb083e72fbc0be8b36832b097c2fd81ad090a0f9c1358f3b0ffa20046e98809103e19148bb9243021e2f240be81dc821f14746ef855d219e0da40f9810f032a198c3d742bb9fce1ff2158ccbb205e2f2a12fccb104be00cc02a845d05620a541358f3b100a1ff440388010eda20243be881f07da0fac85b80790cca45dc085820703e2163c4188a730c3e189c15d9011045a089a15dcbcd205e32fa158c25f006601541358f3b100e1df403c829f841e31da135c12d1825097e12f826b15e241f46d0426b84be09ac79d87fd1002374c40f866522ee163c14f902f056241f40a48bcb199240cc76b42b18ffa2b54539889d15f10a7e579907d197509ae12f812d15b641f460a425f825a097c1358aef1caa347c6038bbf1e761ff4539889d18f509ae12f812d18e6301c1538c7484bf097c1358e5515e909ae24285e708b204b457a8f8b02a2304c65884bb104232e212fc26b17922bd4658864d025a0a7c663889d04bd0a7e326812d08b231247c58151053e305c60480c70602109417d8c1884d709ac5e3812d178a2ec4153d08b22ed09ae096826b182232bc14fcf3b1e9e1ff2135cf271ba6206c8bb8cb084bf305479d8cb283cb0f9c0e1c09500cd06d68bc8be2825b370c09641af805e08bc0dd820f0ef2) (ReplayFast.packedGroup 6 0x21f420a84f11129032e0af8c9a80ef3acc065840f00ca43dc03b80cb023211448be840f00ca22548cd85b90b76148402284fd01163d1c10c82db05ae0c0c0e281ab20b207440c186e505e61d944558cac823311448cd85b90b7645f423d840f0a42019444a8045038a3f6482c8119029213c432f820704320c0c40c81d103061b9417988ab0eca34b42d682fb04863722179c47b0bde0bca17dc76505eb28dc5b242f3819e3afa065c15f1ad6057c6b98077008a17bc179847f0292106c04786230b72032c78985d90e3a005432089750cbd0bce0af8077008a1144176841b011e09fc78486231f8e12cc17a865505e61b9417b8d7f07560d8217bcbd1187d0bce8a087851c120bcc6bc42f59a262f4461542f38b0614642a281651a650bb60af8b948583103c7828e590a4237aa03bcf3d00ed0a0e22f846317cd000e259800284ff011420d84c70c4509c6140839d056909ae2c2851920d9098e0438df30b5a08b4182422b8bde11fc1cd833c80ef0114228841b1416023c13f83df12ca16e4789828100ed08a60b183890daa39943f782ec8427063c633420d9ea23e12102c0f3076d07c680e8c66839b05b47c341b9a37a06e20e1c52f03da12bc01441b9872e14bc33585c283630e5c19e4199928e18ea0c6c1f903130d0c106870082d727a44ec832913b5057e01d8ca6819f07b401484af019d0556597820f1a3505360b08c14828b08fc8a141358be6254a096cd9b06ee3692094c93102c2495208bc6551ac9043e1188d28821b38446d6410ba22e0e1c0c381550549039e2f7863681ab3c4c38e863481972594102865e818717cc0c440c1886a43c2047c4511ce9020e3f8829d030e13847d0851c80ef1c7c31c406782923bc202ac7150dba3fc201dc12d00ce00ec20080970072117424283c300ee020c04780c100aa0b04337833709360fac3c087ff0b1644142ac8f0d0b6e04343bb40c1807601dc0608067090a00ec2008097011e020c24a805d0f061e04400881d0ab2199470885ad0b2a030c59a8b39167639c459e40c3811e2d0c5a28087168d01de01d8c6700ee0304160840108ba01541f583c30efe1e0c3c0833b100220747529197220a1564108810b0fea12642db80d5097d01de033803b00ee030611b90b480ef100402e8097015604a424a8b430f061e04400881d220a15643329177096616b42c481b9019500ee11b803b00ce323c03b80c10362030c57a804501ce00dc04c8781103a117443583ff0b22056c3bf8dd30a3a377c1b4806703621e1470487870eda1ef414a810f04de330422886231d9612cc2d6919d0a96079c0f4842505d208a43e08212821f011401b80990f02207422e886b07fe16440ad87851c121e1c3b687bd021e11443118ecb096616b48ce854b084a08a419481e8821f3304073c03701321dfc6e9924f00ce06c4073814d167d039e22e803701321e0440e864f0c8a17ec43583ff0efe374c28e8ddf04ca294c07c8cc310763312061c03b1961030601b809900ee06b4033848507ce030c6f4810f01ce045c0a28ad716862c44047825301822d1208bc781103a117443583ff1bd21e1c3b680670c8a193c57a85fb02fa294c5f98bfd01b22ffa073c06700ee00dc061810f01321e0440e845d10d60ffc6f48591090a0c74073814515ae2d0c59f808f08a23e9c5a2834b15d239c428b83c71c19039e01b80990f02207422e886b07fe37a42c887851c12039c57a410f806e02643c0881d08ba21ac1ff8de90b22056c3c28e090f0e1ef43bf91d10a32224c8c0835d09661b342ef810f022e2d0c58884512295045e0be80450c462fea087c10f026a2d0a087c17d008a045a061c0990f0220743bf880908ba12140f98bef080a43fc04785771c2217246d185951b360a0c31c87191b4901de11b80671962319c03b80c3021e2bd20a6c03701321dfc6e9851d030e377c13286450c9e2d141bb8b46826b11447d38611029a2ba2087c03701321dfc6e9851d030e1174022841b03320abc087815f1972106c76f8149026a33120afc14902a205841aa81cd074e30ca09ac5190b06106c3c28e090efe204c1a285450e6212cc2b688c709c246c4288410f81321e147048165026a36b43278a4b021e36a209ac1650f0a38243bf85830a3207941ae8545021e36d203bc03701321e0c19d877f10121e1c3b680671962319c14a845d031a057c094840500aa3d7487f906100ee15dc108820b0216163c09a89411061057e3c0881d038645da09ac2950c8a09e2094cad7205e2cfa08bc16504c615145fd810f8966188a065c03703e62fbc8178d9b046e0154202845d013215dc7ae877f0b12081c4048da520c23c7c2b080cb1b45040e129907681cf056c36b852301ce205a061c405021d01361f7863a8077019c0268c67007606c408b403b809a019c01d8c8f020608dc02a84050bf6319c01b829508ba121404c8f5d0aee1dfc3c1820b0b2a162c404833b21fe418403b81291062265c1de403b998201346478c67006e11741e1824d20861e1c3bf87830f0221a43b68809067620742f2920920ca1e941b185170076101402a849b026a3d7483080770ece07c4108849f04e100ee63384cd089e019c01d8485072a08ac2a9839f0d9a030c30483cd0b5a4324708404d846e057c0d6810f006e02643c1833b0efe057c22e85770f12)) (q (ReplayFast.packedGroup 6 0x32e43f282371c9a1dfc6e9805d08c6013c05781870191000e658800300a7008457a40038006160c5b880530196008403b821b00aa31da03bc7e500f60ffc64784510bde00dc03b8fa50252384c1a287870d9a1ef430885ad19020a84609407b8b06117c01b807a80072dc402980cb0042000c085821b024e0174027818b0322121c7af4191813234420c5cd5d036e103424389de824f101c2d08bc9046e2ac2085c0530042000c5b880cb0436042c0c880990315042e1e78407024e101c085419180aa3442093c5db00ab083c4f1400380a62dc406580030b22163c0c887e5006e01742318055024e11ec2f790030c76174c2e880991b5a103438d8713035204dc789850c80ab11ec2f78d5d00aa35920c8cbd319f202646738237080e168455840038196014c5b880030321049e13288870f1a1e040cd4003880e323c04c845107fe00dc11b8fa500ee39346278d3b0f0e1e0c15e81270f7a1e7c0f185ad00e6000c1ee4191812e0174085c03708c601ee11b857680bb2f8c04c8bf280a72dc4065805300f6008401b91310a32160c22f8b0d2282090c3bf805d0aed01ee0658b7100a644c42c1855f012600dc461826502160ffc203910f21ba01ec0c8820f2282090c3c386550f7a11ec2f784eb09e207446b281e708a23d8c2d682868323138428c858308be34447d384eb09e208dc61781d11c9a3834696877f0e62471a03dc5190b06117c89a884b0f02407c8a08cd680a72dc4065802100a644c459f88c304ca01ec2c8819d160901ee0358037161a450412187870eda089c211857707fe474a029c0cb16e244c40c8859100a6067463340538b1e16444618265006e34940db914104861e1c24387d50f7a1db403d8f5d054a078c11282f100a506460658b710322230c1328b8b021506460659131004206420d4c4eb09e207420c8c21b031706dc4f1410b806e08dc726857702161e1a09cc1690585042e2118f0280ab1c642bd84ed00aa18dc3748efd0ba237ea04cc827081a002c00a85d880ef1144129836d1e363f1c2dc85bb098e12c40d4405f809e03f2010cca70042057c02f80411fb6326a02fc02101962dc40c58099006e05f47ec805f082a22542708c7722821e143d9877f10261e1c3b687bd0faa1e2412184f109d61484241912d035a17bc30e8cb908be162c32a8cc5109204e417181a705ca1ab44478265044e10942f680770ade15b460981910e1a38c41f888a1040e32c4344810b03ce1a1c0f1418b8042032c0c581cb18cd02ee39780ba8397017c20a889509e213ac2a181d10caa33120c5c30f00410266065802120e6323a044c2bf22ed01de121803f078218743bd905d0ade15b42f682650316064438682251142228c3f4879b06220824908405d90260afa010cca71792026406585ef00ba11640488ebf0a2e010483e807705ea3a6c1a481a5004203e463b8cb9007e11ec03285ef01120ffc89688950ba21384131884b109e1ee43ca90a5052e0a6c7728f58811338448e4881d0b5a1ffc04383d501da0eec25984150395008603b80cb05ea01740488349034a010474d907d00ca33e418485891a0610546f986ef227a0084044430981220d2467c821313990c1e20a889485eb02641e780cb0bde017422c80911d7e11ec0328fd9082a225425581b9050f14bc1a18610813327f402e80cb0132323a131c463031e162c2b740998122010404c840f0bb102662f7845901223afc020847b00ca103c44a8521102213c4067405d9792032c7ec8b71064e032c04c806500ee17bc183805d050e0ffc44a84e101f211ec65c82630642054c609428788aa25c202ec0f908c611ec03285ef14ba0a1c02e83ff112a138465c82638b160c2202ec05d04c6384417a432793fa0262183c07718cd02660658fd9060e0264065807717a60c9c5f7806521061e147048bf3082a47dc4bc8bb8864f02645a9432180ca3fda186cfd901950c1e04c830717c502660658fd9013232c2184c46320be1dfc6e98813214a20cc2b9409986120264065847b16e2420c55e877f07fe45fc65c43098132032c1838fd91aae11ec0328415112a13845c8815b114a357204cc0cb1fb201dc679830900ee032c5c0803f08c6019420a889509c233e411b858301321dfc409821323450c1e18380ca861301dc0658ce7060f019420a889508a23cd48be43058b2a162c6bf4303807e4722180c5ad054101de03b89d3019508660a4841b04fe282c778806300c2086427b830885f717bc75f847b0372184436e81c3838614bc25581fe80ef01dc65341fb9d62210c18341c59b1a36648c48d90835719545ff4119998a195463b407780ee1154065847b00ca17bc0a484150a86023444a895d1d3a47bc27884eb0f323d640e8854d20e901de0d581c5019601dc08c84150a86019444a84f109d607447ec8ec500d207ec25d8bd105eb3494179c6551b5901de0d580cb00ca01dc179811980ca04620d5c0770196071403282f5035610542a1889509e213ac0e88cb11fb2331411b86551a12462469242f580ca06ac179c4150a86225427884eb03a209c608b8d1083f7315c32a8c2e838b032c03281c5082a150c44a84f109d60bd40e8c521074207ec89e41c58196019408c80cb035711ec2f7806502923b1420a808d112a085c278827d10fa18f41ce837f06b1046612991ab04e2) (ReplayFast.packedGroup 6 0x1bec0b88dc4804301ec0108d370e5a01da03dc00300f606de3248baa80f701ec001802105a219240db8da30b1200ec28c85ab035234d41908c34836f356c69881af943e382c0f240218e5a00820d5c46f0bd209dc11a8edc835309248c4407b8e5a008403d810b800606a203dcd3700ef01dc1248b9c8043000c0108915074e01ec1d382530042000c0d540219892000c08580210006033e0ce81af1a3500862288253074e184c2e386170b7600842f986af0e660b5c067410b8216000c0db410b8006094c1d38613237a1c8c010868d021506de0ce8d511b2e2fac5ce8c451a3506be3258d96835725242998e3e835319245d58d630fca2d120cec6550c9234aa0cdc4291d4104a621a8e8081e3101c078400f801e04a20ccc4070e4d064622a838c8133026432e418d85ba169a0c5c39319cd0626237865882d7103c1dc415f850635a42368be482831d4439c8a3c825312b4090410b8cd2042a090c12109ed049e20a913c823732341098bc28233019420a85212315045e23d8e38821746c415c40ff89c22292073ca350e76295a06fc3a706ae0de436380cf874e0c6a03dce8b0e9a1cec531405380f6014a05cc11b005102860e7907f03ad021e26b80fe80f701ec19290d080f7284c1978a2480ef2e740e28d5080d30dfc1bd863c80bb071c15c402195821d0a009ca1913f20ccc1928a55062a289a001cca702be326c0108af50006004c47280690006004c02e811880d3000c0098c8f1be608b404385ad00ba0a7c4da405d812211647c4847b069217bc12a904b1be63a742e88e8080ab055c0fd401380ba000c00985eb02be01546c286551a29015602e80030026095c02a802102be073403b8c6704ea107c64b8591147d01760108af500260174034800280ef11642f7809108fe0cf429580a11e350176658800308b217bc02a80130bd6095c0b9805d00ee464c00591c304e201ec79d8c77104a06aa03dc031177226cc61740778006004c02a84590bde024423f833d0a5603cc12b8fab0ba219cc37b861680bb00c422c85ef012211fc19e852b0a2e03cc2f5825702e6073478d904b0b5a1bdc33985d10c6e15d485683f500160ffc054815100ba340c6738c230b1e07ea02ec5911316323a02ac02102be017459380210006004c02a805d0bd60f2c586406d8256013c7cc405d8196000c009805d00d301248c9405d8006004c2f5805500d2000c0098c490006004c01085eb19fa015412b821b00ba0504555822f1a2101762f58cfd00aa024422c8f890a2e00c412b81730bde101c02e820f045e2aaa02ec98b185e055c66b4055812211647c4847b0bd6095c2f7836d1e36412c74086f70ba2170c3398049094e01dc1f990ec8027032c0108af500ba02642f7800308b202447c4805500260174079807b021611ec295802109da086c14f81ff00da06642d685d103f219cc783868b0172143c09b809f833e1c842be407b88f617bc04884591f1214ac07981af0e3218dc10185d1051219cc1b786e90eba1a340fc406d845a26d408b819080bb0084001845900aa004c02e80491f4a097c0d685ef01223e241cb847b1dfe16ec167821b00f601b4037819907e643b4253852f0d8a1b2431e828912de0b5c1b7834303a21abc14f816b13d2270c4ee904d13cd01ee23d80770d8a103431b8203112a3eec09080ce80bb037c23d85ef00260154001809108b23e2401081b903f240b41a18319031214bc37484a7059e01ec10d809f00b9037e009805500060084023807b812211647c4847b0bde086c0dc81f9068601dc037819907e60a7c4e589de8027004c8c1801300f6000c04884591f1201ac024807708f61b142f7820303da033c090840d21b901ee7d2801280ef11ec0e1401380420154001809108b23e2410d85ef00f601dc87c801280ef024422c8f8908f617bc0dc807703f240b404f8343063214bc33584a7059e0176073805d13b627844ec80df10bd039e4d589b903be269a03dc003008e318c02a809108b23e2401085ef00ee004e009807b01ce042e30a88f323c9039e10d829f017308b41dd80b90b5a26d44ee8a89198902e60fc87010d1627744f3874d198901ee001809108b211ec2f7871901ce174410286e903f21a343ad407780d6024422c8f8908f617bc0dc82fb031901761078d1f1a12058c61740558006024422c8f8908f617bc12a91e5068618543498701045614bc25381b9081a43b2029c9ed13de0c7c4f84003994e014c0018b70803f162c63340038196000c0108055003e086c02e83ff080e01dc3cc8015116a22541078e33125a344203bc5270a5201dc647405d817201ec02e879880f708dc293852908be00c40858577010e1624662405d853e22d200fc00300aa008400f8407043601ec45a820f032206da00fc00300aa008410d805d00f622d410781b7003e08dc66b88b9236e096203dc47b08aa17bc19e83490a52149c03d405d8042086c02e83490cfa22d4107825a821716b47e381411b9102e611b845f0e9216240ed8cc480f7357403bcfc714a101762038d25048620fc2d6808705e5015689880550fca19e402e83ff046e39343c387bd191e320447b8a510602304a02ec7e50c3a117c14a80310bf608dc72685770efe1e0c2c48dd30676195c437805d1b2a426c7c98ddd0422082c05c405d97c6265c5ff4055a262)))) (q (q (ReplayFast.packedGroup 6 0x2bc132818706ee00ec6bc85e5037d09660e5803b12ed072e242809f081a000c4fb83b3227a1b34821877f0f0220743c3876d10d2093432785e50c1241942d984631ba6221c13786cd009e02bc1b481ad04b2121c65c8519053238344aa89230d72072c1304259809e288c7ae9177021208443b741cb86a224e206ac02f16e1027e206852108f613b4773809f0ba204dc06a9170806b00bc0e5825904c609ac231803b04e200d402f902107fe096c6c38fa71881096e6d9845104b509c6027803b172e2ebc2288fa516c204ac7cc825a84d7121413541cb998600bc5e48b7118ce00b40278463203e056c3bf8f950c9e374c4438265030e33141bb80f88243084c67c402f805e3cdc090803b0a62331c0798c9c8243012488d84531c463cdc01d8121193e305c64286d71e020b4a090cc9b0a6203ce2298091081a1f4487681cb0d323bb4090840d21da1f4422980911dce03cc763402f805e1214661826b80063302134c0031b01098e680825f890a000c67f425b9b6602646d54259890a2ff40018bfa805f319c01d8453005e326c7de8c12805f00ec64d812b005e16445e4804f21c23e641ff87d121da17ec6618cb91dda1744773422788fa01ac27884ed017505fe12a84591f96029c023817e8443013c13b90b2838314647f941bf8b06146446b829880e7407c3c287b30f0e1db43de815b005a17a411b8227235a099443f81870382378c0df8073201608840f14257a262352201ac591025613641c090630f060cec3bf8dd3006a013c6ca896b00e9090e2da83bf139d090636b822f8b6a3fa41178805084a47e2117d0711fd103be7f3877f121d00a6077802884571e54819422984d22ff2067c24705cd004600885e680433f6401040118006033c008421988c6117c5a841499fb23452008c30d0021031e7ec81de8117483c73c4087858a021a008c08b13a60042047c5190355004665385e7011611647c5815119ba031c734801118e631bc6178c75011e31b2063c5e70432179c00187fb194e022c22c8f8b02da39a466e80c71cd20524104c03b192d052601d81250b3a0f0464341258a323262065c03b1815031e063803b1aed031e01d80c71a95023e2c18519080241b2045c5e70196022c69680031b3219346db408b8006022c17680450836188c25984511e123acc653803b192e0bdc6bc408b883605240228623011e16ec2dc827f08a2022c0328dbd07f644b427d84370ce61b7430b81250ec9032e10480cb175a10542f38d2d00060a2c0018d651b6e31145ff420996e2179c06581490452082422a86ef087216b411584b3098a133c7bb8617045a0b9c63642099a22329c76282091a4908a62f380cb029208a422a86ef087216b411584b3098a133c7bb8617045a0b9c647422b8dde115420a85530a2a10d422085270d5244b42d183468453329c06585e700060c5c0018ec50c9a36ac6d18a0318a9089601d8c9a818f35f40e48c41018e34d20fdc1fb16d5026e4ca809a843b138402cc065060d015e23685870a32442c02b883d0bc23fca02bc18f0a32442c0ae883d108e374c4098ff30f6a3e6c02b80b30ae2178c0e0805920ae0dac1c241c797b23b546954121872e39ea031c16702761f6a008c1c7008202440a48a0b08363bc400880631e8e04820b4c40d02d23ef4025813f09aa2c2c21483e30a2a005c75783f88413347c28c85830b5630ba102c4071d59080e04d8a7118f907fe01d8be880370a6c00d41218a2a048428941fb8eca0dcc3ad4121894a04820fcc03b190d07de236805e83db00ec6c041e58b06162c67a405f805a017a0e8c1d11981077e01d8b9483a3194c65341cb8cd616fa0e3c45322fa466c1609066838b14640ad8587211d008e2368000801f008c00741c3881a230c5288e171bb106e6228919b20ce42120d4c4550df6094c8ea91e50661042e0738ca682071adc39186c50679039e32480778006330a010c021194a008400182d08043329c32480770caa01dc010800301ce040c649810b1a55067620387488217117c2c4800320322eac010817d00062d1420382370e91040e0018c9318f6117c2c4817d0206042c5698b3b08b2318c7c382550a320c2c576410b820616242038b7518c63e1c0a88da30a3241b460b410382fa117c2c48103167606a45894103a1ae20743c08c7f1c25039e2c480031a561cb400183a70206456c07340218042042c0ce8d190006192c6c9419d833a192c085802118e106760ce810b0042000c68e8bed08da06e47348c49166634dc027820f071209043e941b980062fb423684591b1e312469b8389048208a46238cdd1666013c10787d2833b0674325802102162e0c5eb819d0a0634320cec0770217000c0ce80218042116480c8f871c4609540a8810b191232940018cab08d6303465185190b0a2102085c021000606e4168845900063e1c0a88e232032192408541b785720ad40dac1f705260872085c58920fa06d456c8bf102162ef20dac45f04aa41f422c85fb036e2cec0da8519108106de22f83c1080e013c24482ab182d042e203826a804300845ce8021000606da03dc04f054500860108ca680ef000c6cb40218006008422a872d00f606e408580771b56140c5f9407780ee162404b83ff0e5a299c12481491a16292407341b98c92358a03dc6b70e462454749407788aa) (q (ReplayFast.packedGroup 6 0x1e2a012c00d004a2dc42038075012d00960148025001a2dc46588cc101d6330a079d1771b5503ae075840708c2408463340eb8066118420383c101d640bc079881d0f021ffc29b905e81e700ec8bb8d7881d7121403590f9074a476c064810b1989037e11b8f212169032616c82db0d5a119a014c00d080e2932012c00d0ab619145d5400d98ee2bd4112800d004a00a4647407b890a000c6d0402980923efc242800301e50096006802503f23cdc0f6803b13e50096006807b01220094035847d118621e413d80291aae115c83d8dc30192037c19f80bb05b604541638c6118fa0ce461b40dfa0323242064c07b001a00a44ea407b844a0034012807b191d02f622b809108f213b429280c921ce0cf4725837f106a068c17084da80f701247df80df17de01247df804f00f602f206fc0491f7e2872061c047245d02f679b8da680f7386c11680f4801b01ec01d80bd04ae003205ec02500f6003401d8485000644c405e8d72801b323c5b8803b00f6009400680c301be319c5f4803b090a000c6c080eb047e00ec726877f0a8235e2075c03b0a4a397c0a89159030e1fc44bb40df818600342068a511cfa16b45e480df046e12140018e4d0efe374c67f897f1b51037e11f8521005a12140018e4d0f0e1dfc3de8dd31b2a09940f3820714fa0adc15982610746045a061c00d17de121400184c3090a000c6d084631c9a1dfc6e98897030e36541328cf312fe193c096400d99620894242800308f610345288fbf0a42102c005800d07f222542e88eaf09e23ee40f084cb029641e421f9202817b227c00580bd089e133486987d71d6e10fc2fa8fb90aa5022622a847d01261494061833d0be213b44a990f30da501ee647822500f6009404440dd88be32f204cc461246902260e18a1d118609948c18ba10112369c06e87ed1c9901ee03d81ff0076077c0a78d8280f7009403d8e7d01be02646d040df81be39f45f740e7842209e206fce7d01be21446d140df9cfa2e8203dc225004a01ec5b880df0c8a2ff206fc851198502a624280e7175901ee03d80eb1b42113c06f84cd1f7e1034528800b175204bc0a880a8825f1b8c75e8ecc81bf03ac6d08171099a3efc2068a5101be2832075c0eb17422fbc0a78da280f733040758d3917de01ec6d140eb899a3efc2068a51096216e42dd84cd08a241147e340df9d7a002c76686f8815f084c6ee40a999fe36a48038bfa804b009463b40578c9e015a012c02515e9022605781fc80e726840e0404b8bd210c2017c5e104ee08e476e80071de90096647802f044a00940258029881a00a2037c87908fa01ac04980a88097323c0178025044a01bc02586450112460c30e85310f56037c5b9807303ca164467d40739c261e0440e85310c3a037c2308649091201cc67f40df881a43742788dd9230611f4049816510f1022620690dd09c237648c1861d0a6202bc3228879030e02ac5b9814d1c26060c3bf881301120ac2057c8c308fa024c477862f025d012e26a80af081a376430e804b07c64374278918301bd02be1d2814b027102a605480ba80df191430e806f01d621e40c38169015d060e40e881b0f02204c709809f174d02be5d48c53015e33fa0b4c40d21ba13c46ec918308fa024c2988165834e0b742eb84db025f0e5c7b140eb881a43742788dd92306187402584d507c6037e2d180df034e0b742eb40df881a376430e804b09aa0f8c2d188ef10fd02be2c8812b0ff102a6170811f07fa175c26d81b080df01ac30e8531074a476c46183ad062610346ec80a9125e060c1d8806f14c902a6206804b09aa385c1f1406f935e26b418f832306b500965e48225004a191403782510b020544057840d21da12cc660804f0132319c7e18cb880df02bc037840d21da12cc0278049013202a40a880df1f8601ec69d40df809e0a8c66f40af81d63cdc037c07b1a790096322806f044a009405780df005a1034298834f17be2fec7d38099030a2fcc456823a81bf0894012806f029e02be05780df0c8a2d5206fcb4f169a0574298840d1f4e06145a5812b0db501be012806f16a602be03d8b8e80df0094112814f0c3a01bc0168bdf02ca384c3c3876d0c922ffc5f983b30b060d142cd823b06462552012c645004a08940578b53081a2ea404c8fa7009e2e045d28d6d16bd02be01280af0c3a0a145fd81eb036a0bf2057c02d04421e343c081f0804b1914012406f881a11e441384ed1dce002c0378e150bae0f84336842d12b615e40cf872503a604dc6874025804a089204cc4510131009601283a70c922eb45d486f11f4a094c3b28761059a037a012ccc104a611441d3861d029e08dc14285c50de23c5429e87650ec2009406f40a3a2de206c6e98220805f02bc01740299bb201ac0498453009243b40518fbb005221e206ac00303d902be03a8cc28113117c2c185190111027e22f8583234501d68988224806b00ec898848504d100be6478bc9198600d406a802f005a1214001803b00ea0ecc6c0809f081a36a489e86cd068a05840b28c5302d234f203ac485000600ec6c084850006013c23181ad013e36d46d481af046e39346eb877f04ca09cc1378dd3015e064c0df8e4d0f060cec3c387bd005a01d40f182eb05aa1dc4097904f17a106fe69e83a71df100be06a8035005e013c23181cb04b2410c3bf8dd3110e) (ReplayFast.packedGroup 6 0x140be802700d605ac84284510966012c1428bf30b8a07141248bde80d70174002817d004e014c01a8bfb1b5200dc16f89a280bb00140288bab000a01440298b81004e0014028805302fa00d45d48b53000a103c84284b31f4e2e943d589c680a73cf40024035943a00d401386451a02014c11f815b22861dfc3c28e091b5601cc5fe4053800a2eac028c40f0fa2419c8764035a0e60012013cfd900090096133822880271e047b54005800a2bd2006c0390782056c80e8519068a425c3bf4005801a12140e88004801b2bd4006848500ed00363268004801708d47d14009853a1fc438c84f509e6068c89d83710ec1001663b800d080e0f3c242800b000a002422b8013004a000c12a901918ce00ec0148027060a107c51f4027804e07d2014c6ef12b2185c8f285530b4a04d2012c00d0016001400480130076101c08e8c9c8027115c049913100d611f4461887910ae09ec00982552032029c01281a7023e36ec70a862f0c320cf2009c8c304ca44c420380131c0e331a009d07b1b8611f4035885710f200a40d68025034e0b6c16383131186191469e8013055204442fc40139a7a04440094029918609ec23e806b10ae319c0b790c3026e0aa40eb4025918609ec035845701260cfa004c005001600340048029004a12140018051006a014c1b280dd090a000c203819d21ae08b440e84dd0f021bec82f81591909014e3248033080e014c40e810c80a71e043ff905f07ae05642d681a11a8101460548025005210e42d680f1174900a601284850006101c1e7802916e200ec0ed841f00a236246be8589147d014620381db00dd00a60128455090a000c049847d005200d408180511a0212140018025005200d423e84550126040c02886491a0501461d283ad0296075c0a8905f0f0220744c780dd21ae05046654035880e076a014c025015212145c0806b00060e948ed80c8804b115424280030126101c2928481067a009433e802783220be2012c1df090a000c04440099982122c0064005801600340148051001200940138255204e101c5f98e11103a207c03e87ff067605e45dc812b1f1e00140708bc0804f40645e9402580120144014800b001a101c1e78027004a0944029805c804b0034005802900a200248138027079e00d4095802500a742f4078402597ea191401240359776042c5db4027880e009c12880531796101c3228291006901760698bf4804f430c5e9400980a200a4005800d080e013c0048255204e009c81f8c11009e101c81f8255006604ac870807f0b2a16b44ac8cbe804f4064633400980a20034004804f080e40fc65c400980a200a4005800d010a094400484630066101c1e78075112e1e343ff818b07ad0026128804f08ae00cc20383c102de388c075802707aa12cc2ab86cd00ba381469e82bd06b6035c004405d88ae101c711825100b9021600580292186319a03ac21318be08f467d405d83763052029cbd5047a2f3a028c485001a002c01480510076014c001805d04aa1214001805108ae0f3c05e806f03221bbc066895880df00ec5084053801a002c014805300a2115c048806f044a14944ad862d03aa439a037c03b00a2017605e8c9e80a7191430e803b00a202f464e4051880e406483d816f200a12cc88387ff004e014401a86451795014622b816f1cfe401434a8525012211fc1a0808b06a500d60bd8c00804f00cc2318204804b101c2da8e050472381c85c8805136a07bc028876d01cd002e0518075006a01d401d8025014600342038485001602c4029802718ce1fec156886b103601747e58047022e196c61e405d807601746c34027801601bc058800b080e0264042802701c50216005847d0122011c05d402782120ab4435802718a1014e0068025014601d4058800b00a603cc01d81251b0e35f46318f8702a20212079c03b024a101c02e8c631f0e054464c80858076101c2c1906d1815017601d80851af5014e0518025001a01d4058800b080e014c6d98c6301e620743ff811480a7009405183a5075a01ac8ed8879001a01d400580f504aa318c7c381cd0626032453280532232017207ac075198102c601d8d730162002c6d0806f88b201ba058c03b192e32d41d2806b23b6002c06491c4801700ec203800b205e02c407a817f193903d663382ad0076020460540e398b2038c68240b18016101c81780b10102230c13d84811f563854477867101ea11647ba40b182fe3302005c03b1ae6002c6d188c304f612046d08fab1c2a12748e2400b8076002c0bf8da0801743e480a8d7500163f2a03ac0a300ea02c208ec485032902ee0358879044e02ec1fe85c10239042e2da80f0816302c401280a3001a28740858081080e191408b922d1185045e01d8c67055a3102085c40703b902c6051800d080e0f048178cb12446191465e40a39792028c058826a821330941538cfa81eb33fc1568c52816332c4051800d090a000c01284630066013c01d8407079e12142da83bf07ae1d7c0cc807f016229043fe82110416107c6e984ed112e42cc527810906d2139a075c46300661ffc10240a39792330c006802501ea03ac20380a318cd02c601984070b6a38143af80b104a2034a075c033080e042c0758db304aa318c05881159e763152085c6450066101c1e78e050162094416540f5801a2fbc6d180eb809e))) (q (q (ReplayFast.packedGroup 6 0x13c57040e388de038a07dc277244903d604b807e8187084c06140cd819a02fc05840f3841e1a92078c07f017e01ea075c24f0139039e0c7806681c709dc6fa897a81c3063c5b740df846a0622002c00502a903760028a6081b3001467640d7800a34da06ac005173d034e0028aca81a300145be40cd800a2cc2065c005081103260028b98818f00145cd40c3800a33ba05dc005165902c60028b16815300146a940a7800a350a051c0051a99027e0028d4e813300146aa4093800a3392045c00515c502260028d8e810b0014653407f800a322203ec005181901ee0028ca880ef00146554075800a328a037c0051a3501ae0028b2e80cf00146c84063800a33c202ec0051ad1015e0028b2080ab00146b54053800a2e4a022c0051acd00ee0028b2a806f001457f4029800a2c22010c0051739003623c85250679001e7a984351d290016002848500ee0032002c64d000a0c3c0038bc8803f056c645400b857a048c5004007890a003403b80210c9a007c00380290782002c07d8c748017193400f800b18e500a63268045003f012c002800d20fa00a41e0801f0016001c5d280fb1741007e002800d20fa031a005c04b00421934003800d000a007c01b80411d36002c68440378c9a007c5c3400b8016349200fc00d000a41f40548005001a41f40108007003e08b47d18ba48053001401b800c8043012c326803b001a00147ec81df20fa0524002401f801a005e22a8028800f005c003800d090a000c0258d00800f005c242800500760034001800700a6012c6c18da306423f6462a8a031b55001e0038485000a00ec006800300a6012c00f8d83004236da029c00d000e1214001804b1ac5007e2428005001a000c0ed801f1fb2072200fc007090a0014008800d0006007a01bd07d00a5007e21c83b3055e28c4098401798ce00340028485032e0042006ccc1000a017400b805700aa1214602803700e2018c1ff85e71fb219145f98bfd08be016429084f10c9e00345ff801f03e5018e00b885500a9017601d8005090a301401b8be880af001400b805500ae1214602803717a5015e0028485017e004202ac005090a30140038be3006f005c2318001006d007e70f801e808b001c6884037802e0174231800500e216d432790430f0e1db43de88690efe093417380390782179406f826f1fce182429a806a803f01642758543226e049a00bc04500ba2dc49218017000a12146028007077e16d4031806f003e015402b8067010200dc5ef406780ae00dc5dc405799be0204611405598ce162c02b851900a9015e002807103e600de0c78066803f00142428c05002e001c1df806300de0104038807500ae007c0d28c6700f607cc190803680f7001c0c7824280af308c6258057177101d618e85b5000a034403982bd0412286c20a812280df001402082c91b86304c64085b5000a0af4633830307fe048c50d4063802e33e40028485180a2fcc00381a501f2090a00bccb908be0014020911b1cd216d40378d390a3201d4619806302ce030c1ff8017045a081c860407587820aec758406f800a010488d806f00c60ffc11e406f800a0104503806f00e6032a037c0051cd201ba039c24b0976058c120406fa31a08f200bc0050276380c00b813d1ee5019e0d289ce80bb001c6474053800e2e42022c0051fb2089201bc5b5000a0c7436b824b02ba08bc1be84b309760ffc2008c3f02863b44046894f14b5009e140818d2495001e01b8007090a03540134007806e194c01d80071a2900de01380050582001e2428027000600140be803717f600140298065081e009c44a84e108f6001c0228037090a000c02e815b114a019a02ec02700ba00dc12f40679fb236a202ec0051e7a014e0138485000600dc0f64045800a3acc01b807b004d00de01b8007000a12140be8027000608fc02985e52086193c3c38bff0eda0112029c00502fa07fc01bc05d000e00142428027000600dc207806508f6225479e84e1049a410c32787870eda17940228d0302b6229427f4045881e019444a847b008a014a01bc05d000e00ec0028485004e000c11b803718ce056c8a1864f0f0e1dfc3c287810eda382440e807322de0ffc6c28d7914a6036201bc007090a009c001803b046e001401b85e5249a25dc1328ed3040e402c2d6841b008a051c5298ecb0e3610a431e405d800e001424280270006011402e840f00ca11ec44a8eb3049a410c2f287870eda193c6d2805380a6019a035d00b20ca07a417487c30c15019e529868280a71c6c278805280bb00ec0028eb31ae5001e24280270006017446580071751014e43e8118800f009c002805d119605f403580651fb20164033821909c2014c5c08b53174a063c8958519013e001c467405380ba232c0298ba080d7017446581de80bb017402980051336121401380031752001402e805302fa2e3c5d0800503be3f645c08b5300ae2e9202ec005008a281c11240539d660012013c0051d66009a028c32d07220a82013c027044900d61d18eaa804f009c0dc8004804f490c01a802700a2012c6d14051800a05f45f74035804e00140288ba0804f009c029803500ba01ac680800502fa01bc84284b300ea2fdc11b81c480eb3e446d5406f82b601942078c011b5e3e44259917d085203fc1fb406b80ba00140be805300d6012c5e9406b80ba) (ReplayFast.packedGroup 6 0x2ac04b8009017209d400780231ae633ac0ad83ff007241043c28e090efe374c11f8b27009e009c0658d8507a21b442c98816801f02ac04b802908061dfc5829083166d002604b83ff09a2010413a8043028648fc00487331da20402002c003001e001400e806908d2007c02f4035812a18fa00fc00300d2339c6ae8003047e063c00f809a8047008c594401d8156025c01c83c1003a014c2f2823f2082011c3bf89171af1007602d840316862c140738b3e800b003c00180950002010c0a18035000a10747b28ed1042e06047b9400581ae036400280930152029c04f824f0229001606c8005015600e404b90e9049e027400e878518ce01742aa8044806b00040a18043001e000c02c841d1eca25e4768821700c209f401a82b5045a041c259806300ca0204055811b0135018e04a8935037a330202cc07f000a02ac1e08039012e43a400e8c6700ba01140ad851901dd007601c805b00ce018c07e8074801f000c055800f003a0164020811b190e025428e878d0f0218fc1014059815609d400280d7012e024c04f80b102b2084c77d401d812a45cc06b805901ba007405480a7049e026a00ec059015600e404b90e901d61dfc6e98116801f000c00080ab02ee02b4007808708ea010450a8e73023600741ff85c91a9211a402d8f8c810f09d404b8a8d0131003e056817709a202ac0a1917309720314043800f0d5e14441ff80f48103007c633405f99d2357c6ac805f163901a66718d471a8a07dc58a406599c6351c7c88d4480a702dc82f877f1ba62bdc05784031af5011e85a877f1ba6011c0578200808f2cd458085dd16450016055846902bd000e00180850d0a0002001cc8f000a11fc02391870005011e002804700a6019403883bf043631dc8f98cc080cb021402bcae515e9014e0238005026a00845d49149172a100c082811f16c9011e5b8800101d20212002c10318ce2dc40298cb9198225fc3c68047000a0004032897f0f1a11b402b8cb080cb11b41e0817524562852002c071015601640d2821b000a270a023c00101d2011c06b806701d2019403d404781d2011c164806700f625fc3c6846d0782485403a406592fe1e3401985b50149015e28c922880a7040c029805700ca2c140328af700ca000403480b3167d01a60748aee80af014c02b917315a22b3456380b31591015e0298acf08ea000420e81431bb602344bc842f042a085c03082e3214e0efc0348b8101c2273a029c05700a6020403d80bb18cd031e2f2823304ce3b7205dc067016601ba040c06b00020c84633807b00ce000404080d700aa01d42f291fe80a7015c06980c9018e146423680d101aa0f047f1818f08da1e34425851d026608740294057a42e015a045d1731589015e0008dc3004100060818000809b11fc097804d087e0462000cc8f00023302011c4031b010006609808b0fc2022c05d80bf000202140118033009e03348c78d1f21fa1e1c3c187bd0676015a066c0bf019a033c6b98a811a3d033e06d8c9a819b100c64d40bb810a008c0458001009e02ec25d90630b4205843bf878507fe100c6e98e09004e4524065cceb1fae361205dd149009e02ec7ab8cf301b633aa05dc3ff080639ac6b9408b810a00046f38b70800300046278001010a00dc0118033009e11b40458c4b01fa02ec05f8c2281772914617408b88ea12442268b5e800332e401b8023009e11b404588890bfe02ec0008d1e817702fc679408b810a022c226884c8117021401b8ba10a3211b41e0849307fe0aec79d4057848e00cc2da820f1dee033a020c475012e0ffc7394037a42e0212011c0b9163602e45a180b9008204c40118231164d008e05c8041164e04ac011813101722ba401b8abb161900de476877f161a00a6055812d012d008e09880b9004604c405c8041015600a423a803715c22c1c59280bf012e2bf41ff8e7301962c8a01bcb0d00b611a423a8039015602fc04b83ff006e2b9c56e8e73031e1f9c7ca4037817e016c234847500720f04739803716062c0428c816101dd00de4448b3e8053015c04580bb0052016c44480cd006d04d605c8ace826304ac23a80b91d1a2b3a097c475212a04b61ff804c825702e4035411987fe261a073c23f10ed032e25d8f90809b11d486a842d085e0132061c1191a4902e68b9808480cb113420e8dda809b016c2348dd3101214746ef818704ca0132020d14900d601fc03d83bf008201942da8095049a0972032c0410156025c03e80bf00c611ec20a912d0b9216d41f388ed02a61e1c78888690eda12dc25e824d0bca0f1483286090d6a1324065404193f601ac03f83bf0081016607380c2808301ec20a85210a8607642da88db00b201940108041017101e623483c30f4a177c4c340138066013c03c80130ef1008e0118b3e820b11d438c8104825308fc5bd412799fe33ac5408cd6824b09548d941238b6a3572059c267031e11b405987bb0f19047e3288b76823b35e408cca811749045e28e8054804f376c2178719107649241ba400988fe0a743f8811f034601a40138443085e0022082c10510e610fc407822b0afd00ee6e1803a822b063c04d411185de4072086cf71059e1a7487140a190320282085c16d04a246ca084c20f13ad00be237802e81cb1cb4072401d887e04a2007c01d001d040e48d800281cb187407240ff80b6)) (q (ReplayFast.packedGroup 6 0x45cc00c8085002e3d14005821b15ea31dc00385fb077e0004107864710b62792004c009000d002e0428017003600642498e95086a002c633802382de21ec28390528017006404280171e8a323c042917309260ffc005803d03662bd200dc55f000e17ec055801b00460f3c0d282130485008e00d8017010a00647a280051aca0394673401b802e00647138023000a006c00b8019010a393c015816f08da001c24983ff12e63812011c01700320214861822d02de113400385e1004612442498c0f07fe1b341b340238032005c7138c8e8037006400b8e69000e00045a386431689005e0108cb08017002c03e8007006e463c8b980ff01c500463238006801700846254007804e001c0d680231982021400d80ab0172005c042801b1982008c01380110b32001c0d683bb001500467a2844d0dde379c2498491086a066c87891bd0a0a07ea005c01b004633042cc8007010a113400880ed00150046377849309220bfc060400b8156009c1468a05004e0042003c0231982006c04280ab001640646248de702de001c01280290a0e124a014c4e920a5009605081ce801700a401180850156009430e800b1982006c66b80179b8616647a28255024a461c00b821f1e4606dc37a85510cd2258c2e1850f0ce2104c8754029804a002c6f6876d0f263b64582402782063302012c023003600040058cc118ce406410d80ab051a31ec57c82670211002e0118cc100360214055810320fa39a45218dc3051a00946708cd9184e1074133800a804b008c042801b1cd243ec892822d15ca33ac76a876d0f2609dc09080b48047008c01080b9166d008e0008023004e00c40108025005e0ffc0d98c4a804b00a40118027031e00940278cc100360214074817301be3422014c023004e25fc3c687c91bda0092013ccc1010a00848d28d9a804701c4660801b010a00840558023004e000401a828d1a46099c10d8108804f00840008cf680470084038802919e61874660801b010a008405580351a3d00760ba8a148037004c5d480210036004c5d0401b8002007401381a9010a00bc1ff802704da463c055801b0046218a017c4930109009e000801316ea004c5c380850896004c07b8b94804b368c010c0850032009c0748021035a14c43e3802500320214010849322e6379c1ff802f167e3b046ae402f810a00640138de701d2313a012c033010a006401380e90006008428c8587004a01b44bf879518a6235c29f40258042021400c802701d206b429887c70042063c28c8033010a006401380e9000611bc01c803f004a00bc61c4025810a0064892822d00060f04012403f8a322bac56f85e10b6a0f0401f87a50ffa26741eb40398042161c28c808502ae124c8b983ff20da2c6a019c0850032009c12a821f010a00640138001004206b429880ab024a095483e81b7069a05fa013c039010a31dc0018043008200640228027191e00cc20180f2804f11cc2268026808b021402b80188087326c04284110031009e20b80268083330463b8647000500e665c80ab00020a340108587000609dc504403780023152016c52d0d860cf2012c46f01f5008605c8af5003202146339139004202e42268531005a00e40208043021600946278d3b00e60af436b8d5d0092105c1f0810d1c5a2882012c019010a104489c80010a32009401b8c55008a30fa01bc019010a0004208802500e6326c01b826d1ac500de0008019010a104401b8024808b0f0c0d540258a3211b400c8085021634fc69985e1078600943bd4043803202142088021000202ac68a8d2b1a4a0f0c23485e10a321dec3e78239038d010600c8085082200840008d811b6636a469483c30a32021400c810b035634f201cc019010a104401080010a6202ac62480351a2a34246958d25006f0f0c047403598923cdc12a91871e46087c34991bd0e0240440da9262805b02e414a820f000202ac10d828d0022275a014c1131db1009e04880491e9500963e7897a804717a413b8fd30f1a1f241474021810a007e6f38018803b004c5d5401b80262e5200cc01316e1005601080138096000a008c0ab004a088a007d0f7002a3b9c87b870b001900261e0853e800b00046b1400399860006000808508ea111a000c0852292040c0048d490002000c0048005001e2c74016820c801f000c5408001800200246884005a2e60012004c001000600240078011021e3602008cc9b08ea02540088a0f0efe374c404804d0a3a497c03c90cf0ad20472008c2451619003e001827500aa01ec035806f0026091c00d4009800200248b980108013000c0008037000a326c004800f009a1dfc05b905e801f002402d8469007232ec05b82131f29002611f8009216a01343bf400980720024093805b08d2025407e80c28013347c6cd801919e50016000800300aa01ec540806e8003000c055800500123524002800f003a11d4248842f09260ffc000813f21ea02ac0018009006a2c6c1ec8e4c803b03c4001400f800600148b980f0801302fc04b83ff092643a2002c003000a002405c800f003a007c3bf804d1a91007e00f8ce9163a407c6ac401f812a007c0a28afb0252393200fcf311631007600280090172003c6a48003012a0004268832b0c7e01343bf8202801f000c0558275010e024c05380b1010600b443981110145002600280030002) (ReplayFast.packedGroup 4 0x85000209b464740018002001466040019b9a2dc40018000800b200c000c0011791000e23b8e8c800300640018011000201dc6f38005000232f40088003800600240028d248007001c00b800b099a00640048005024641ec69d84d100060144627400b80120014005843500ce005c00c84570921002e00c80170012001400385fb0156414c0d2800d1e8a048c1df800b001203e44e7400d80120014033400b8012001467c40098012016c00180e3000d0026004800b0032379c02a400b802e149400c845701220004055847909da439c006802d0da602f4011800e8013007c0374005802e002400386470032002c009801d0a2e1234004846d000e00141e080c68027006400580010042004c6e1808880270044004c0190016021424680e918da002c0429139002a084c0098ddd0f2a007428b80e90002002469540158016021407480148027006c01080750016370c009401b8026006c00580e9004a05d48778aee804b004c00580e9003600560108d1e80270054009808a8037002c01080130036123401280c91d66034a012c4d5091a0084775803a8037006c000801300222dd200dc01b0002004403b401b8042006c6ab800b02ea43bc58d401b800200840088da3000e0f04005846d003a145c063400b810a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26484 : (runProg 6 (evenMask 217) (s26484,get4 s26484 0) p26484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h52 h56 h72 h77 h82 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u18 := (R (R (R (R (R Z7316 u13 13) u52 52) u77 77) u82 82) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s26484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),(R (R Z4813 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,Z7170,Z1819,Z1819⟩,(R u56 Z2764 56)⟩,⟨⟨Z183,Z3858,Z183,Z183⟩,⟨Z1183,Z5132,Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z509,Z4132,Z509,Z509⟩,⟨(R u91 Z1424 91),Z6787,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3207⟩,⟨⟨(R Z721 u77 77),(R Z4652 u112 112),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1606,(R (R Z6942 u52 52) u116 116),Z1606,Z1606⟩,⟨(R Z2433 u112 112),(R (R Z7791 u52 52) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4836 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1879 37),Z7196,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2808 56)⟩,⟨⟨(R Z294 u72 72),Z3882,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u56 Z1216 56),Z5190,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u57 Z2080 57),(R (R Z7369 u13 13) u77 77),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R u91 Z558 91),Z4324,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z6848,Z1502,Z1502⟩,⟨(R u37 Z2290 37),Z7675,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3257⟩,⟨⟨Z768,(R (R Z4749 u8 8) u72 72),Z768,Z768⟩,⟨Z1642,(R (R Z7023 u52 52) u116 116),Z1642,Z1642⟩,⟨(R Z2511 u17 17),(R (R Z7837 u52 52) u116 116),(R Z2511 u17 17),(R Z2511 u17 17)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1106 18),(R (R Z4862 u8 8) u72 72),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1902 101),Z7263,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2858⟩,⟨⟨Z352,(R (R Z4000 u8 8) u72 72),Z352,Z352⟩,⟨(R Z1330 u25 25),Z5750,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2141 u44 44),(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨Z1536,Z6876,Z1536,Z1536⟩,⟨Z2348,(R (R Z7729 u52 52) u116 116),Z2348,Z2348⟩,Z3276⟩,⟨⟨(R Z801 u8 8),(R (R Z4767 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7057 u13 13) u77 77),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2590 u82 82) u116 116),Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4901 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z7297 u13 13) u77 77),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2923 57)⟩,⟨⟨Z480,(R (R Z4038 u8 8) u72 72),Z480,Z480⟩,⟨(R u91 Z1390 91),Z6755,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z7442,Z2170,Z2170⟩,Z3188⟩,⟨⟨Z689,(R Z4564 u112 112),Z689,Z689⟩,⟨(R u27 Z1560 27),Z6915,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2383,(R (R Z7763 u52 52) u116 116),Z2383,Z2383⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u18 Z901 18),(R (R Z4790 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1761,Z7126,Z1761,Z1761⟩,(R u37 Z2703 37),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3642,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u18 Z990 18),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7177 u13 13) u77 77),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z190 u72 72),Z3862,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),Z5159,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7354 u13 13) u77 77),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z518 27),Z4156,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z6821,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R (R Z7639 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3211⟩,⟨⟨Z729,(R Z4668 u112 112),Z729,Z729⟩,⟨Z1621,Z6979,Z1621,Z1621⟩,⟨Z2443,Z7796,Z2443,Z2443⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4843 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1889 101),Z7228,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2815 56)⟩,⟨⟨Z298,(R (R Z3976 u8 8) u72 72),Z298,Z298⟩,⟨Z1229,Z5262,Z1229,Z1229⟩,⟨(R u121 Z2100 121),(R (R Z7374 u13 13) u77 77),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u108 Z3090 108)⟩,⟨⟨Z570,Z4360,Z570,Z570⟩,⟨Z1507,Z6853,Z1507,Z1507⟩,⟨(R u101 Z2310 101),(R (R Z7682 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z774 u77 77),(R (R Z4753 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1647,(R (R Z7031 u52 52) u116 116),Z1647,Z1647⟩,⟨(R u121 Z2529 121),(R (R Z7843 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1112 18),(R (R Z4870 u8 8) u72 72),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1933 101),Z7278,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u56 Z2867 56)⟩,⟨⟨(R (R Z429 u13 13) u25 25),(R (R Z4008 u8 8) u72 72),(R (R Z429 u13 13) u25 25),(R (R Z429 u13 13) u25 25)⟩,⟨(R (R Z1355 u82 82) u89 89),Z6719,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2147 108),(R (R Z7396 u13 13) u77 77),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z609 108),Z4482,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1540,Z6883,Z1540,Z1540⟩,⟨(R Z2354 u38 38),(R (R Z7737 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3280⟩,⟨⟨Z809,(R (R Z4773 u8 8) u72 72),Z809,Z809⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2594,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1152 21),Z5065,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1971 37),(R (R Z7304 u13 13) u77 77),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z486,(R (R Z4048 u8 8) u72 72),Z486,Z486⟩,⟨(R u27 Z1396 27),(R (R Z6760 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2197 108),Z7450,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3195⟩,⟨⟨Z709,Z4586,Z709,Z709⟩,⟨(R u27 Z1570 27),(R (R Z6922 u13 13) u77 77),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2395,Z7771,Z2395,Z2395⟩,Z3319⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z4797 u8 8) u72 72),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1774,(R (R Z7141 u52 52) u116 116),Z1774,Z1774⟩,(R u37 (R u21 Z2716 21) 37),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1003 18),(R (R Z4825 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u108 Z1849 108),(R (R Z7183 u13 13) u77 77),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3868,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1199,Z5170,Z1199,Z1199⟩,⟨(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R Z7359 u13 13) u77 77),(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R (R Z2061 u72 72) u112 112) u120 120)⟩,(R u121 Z2976 121)⟩,⟨⟨Z534,Z4188,Z534,Z534⟩,⟨(R (R Z1470 u13 13) u25 25),(R (R Z6835 u52 52) u116 116),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u108 Z2273 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3236 u59 59)⟩,⟨⟨Z734,Z4722,Z734,Z734⟩,⟨Z1629,(R (R Z6997 u52 52) u116 116),Z1629,Z1629⟩,⟨Z2450,(R (R Z7808 u52 52) u116 116),Z2450,Z2450⟩,Z3386⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3719,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 Z1098 21),(R (R Z4848 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1893 101),Z7242,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2847⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3982 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1249 u120 120),Z5472,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2112,(R (R (R (R Z7384 u13 13) u52 52) u77 77) u116 116),Z2112,Z2112⟩,Z3105⟩,⟨⟨Z593,Z4430,Z593,Z593⟩,⟨Z1512,Z6860,Z1512,Z1512⟩,⟨Z2329,Z7695,Z2329,Z2329⟩,(R u56 Z3266 56)⟩,⟨⟨Z781,(R (R Z4758 u8 8) u72 72),Z781,Z781⟩,⟨Z1651,(R (R Z7037 u13 13) u77 77),Z1651,Z1651⟩,⟨(R u18 Z2551 18),Z7848,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,(R (R Z4882 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1937 101),Z7284,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u56 Z2874 56)⟩,⟨⟨Z459,(R (R Z4016 u8 8) u72 72),Z459,Z459⟩,⟨(R u27 Z1363 27),Z6728,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2156 108),Z7426,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3172⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨Z1544,Z6896,Z1544,Z1544⟩,⟨Z2374,(R (R Z7744 u52 52) u116 116),Z2374,Z2374⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z826 u112 112),(R (R Z4781 u8 8) u72 72),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1726,Z7076,Z1726,Z1726⟩,Z2632,Z3539⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u21 Z1161 21),Z5072,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1985 101),(R (R Z7335 u13 13) u77 77),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z496,Z4074,Z496,Z496⟩,⟨(R u27 Z1400 27),(R (R Z6773 u13 13) u77 77),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2205 108),(R (R Z7464 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3199⟩,⟨⟨Z713,Z4614,Z713,Z713⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2406,Z7782,Z2406,Z2406⟩,Z3337⟩,⟨⟨(R u27 Z945 27),(R (R Z4802 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,Z7161,Z1799,Z1799⟩,(R u101 Z2732 101),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R (R Z4831 u8 8) u72 72) u112 112),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1857,(R (R Z7187 u13 13) u77 77),Z1857,Z1857⟩,Z2804⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3876,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1206,(R Z5176 u112 112),Z1206,Z1206⟩,⟨(R u57 Z2067 57),(R (R Z7365 u13 13) u77 77),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),(R Z4226 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z6842,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2278 37),Z7662,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3245⟩,⟨⟨Z757,(R (R Z4738 u8 8) u72 72),Z757,Z757⟩,⟨Z1634,Z7010,Z1634,Z1634⟩,⟨(R Z2458 u44 44),(R (R Z7814 u52 52) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z4856 u8 8) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1897 101),Z7254,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2854 u120 120)⟩,⟨⟨(R Z347 u72 72),(R (R Z3990 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5545,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2134,(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),Z2134,Z2134⟩,(R u57 Z3124 57)⟩,⟨⟨(R u108 Z600 108),(R Z4443 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1527,Z6871,Z1527,Z1527⟩,⟨Z2339,(R (R Z7719 u52 52) u116 116),Z2339,Z2339⟩,(R u56 Z3272 56)⟩,⟨⟨Z793,(R (R Z4762 u8 8) u72 72),Z793,Z793⟩,⟨Z1655,(R (R Z7049 u52 52) u116 116),Z1655,Z1655⟩,Z2573,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4891 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1941 101),Z7290,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z469,(R (R (R Z4024 u8 8) u72 72) u112 112),Z469,Z469⟩,⟨(R u91 Z1380 91),Z6746,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2160,Z7432,Z2160,Z2160⟩,Z3179⟩,⟨⟨Z685,Z4542,Z685,Z685⟩,⟨Z1552,Z6902,Z1552,Z1552⟩,⟨(R Z2379 u112 112),Z7756,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3303⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4786 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R Z1737 u38 38),(R (R Z7114 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2644 u116 116) u123 123),Z3564⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3835,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1173,Z5100,Z1173,Z1173⟩,⟨(R u101 Z1995 101),(R (R Z7340 u13 13) u77 77),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z504,(R Z4096 u112 112),Z504,Z504⟩,⟨(R u27 Z1404 27),(R (R Z6777 u13 13) u77 77),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2251 108),(R (R Z7479 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3203⟩,⟨⟨Z717,Z4642,Z717,Z717⟩,⟨(R u91 Z1592 91),Z6935,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2429 u112 112),(R (R Z7787 u52 52) u116 116),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3352⟩,⟨⟨(R u91 Z970 91),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,Z7166,Z1814,Z1814⟩,(R Z2748 u85 85),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R (R Z4814 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,Z7172,Z1822,Z1822⟩,(R u56 Z2766 56)⟩,⟨⟨Z187,Z3859,Z187,Z187⟩,⟨Z1184,Z5135,Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R (R Z7350 u13 13) u77 77),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z510,Z4140,Z510,Z510⟩,⟨(R u91 Z1425 91),Z6788,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3208⟩,⟨⟨(R Z722 u77 77),(R Z4662 u112 112),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1609,Z6974,Z1609,Z1609⟩,⟨Z2437,(R (R Z7792 u52 52) u116 116),Z2437,Z2437⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1044 21),(R (R Z4837 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),(R (R Z7198 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2810 56)⟩,⟨⟨(R Z295 u72 72),Z3883,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u56 Z1219 56),Z5192,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u57 Z2083 57),(R (R Z7371 u13 13) u77 77),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z560,(R Z4343 u112 112),Z560,Z560⟩,⟨Z1504,Z6850,Z1504,Z1504⟩,⟨(R Z2299 u13 13),Z7676,(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z771 u77 77),(R (R Z4750 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1643,Z7024,Z1643,Z1643⟩,⟨(R u121 Z2516 121),(R (R Z7838 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1107 18),(R (R Z4863 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1903 101),(R (R Z7268 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u56 Z2861 56)⟩,⟨⟨Z406,(R (R Z4002 u8 8) u72 72),Z406,Z406⟩,⟨Z1345,Z5776,Z1345,Z1345⟩,⟨(R Z2143 u44 44),(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z606 108),Z4466,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1537,(R (R Z6878 u52 52) u116 116),Z1537,Z1537⟩,⟨(R Z2350 u38 38),Z7733,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3277⟩,⟨⟨(R Z802 u8 8),(R (R Z4768 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7058 u13 13) u77 77),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2591 u82 82) u116 116),Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u82 82),(R (R Z4902 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1962 37),(R (R Z7299 u13 13) u77 77),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2926 57)⟩,⟨⟨Z481,(R (R Z4040 u8 8) u72 72),Z481,Z481⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6756,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2188,Z7444,Z2188,Z2188⟩,Z3192⟩,⟨⟨Z690,Z4566,Z690,Z690⟩,⟨(R u27 Z1564 27),(R (R Z6917 u13 13) u77 77),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2388,(R (R Z7764 u52 52) u116 116),Z2388,Z2388⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1762,(R (R Z7133 u52 52) u116 116),Z1762,Z1762⟩,(R u37 Z2708 37),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z992 18),(R (R Z4821 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1845,(R (R Z7179 u13 13) u77 77),Z1845,Z1845⟩,Z2784⟩,⟨⟨Z191,Z3863,Z191,Z191⟩,⟨(R Z1196 u85 85),Z5162,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2058 u112 112) u120 120),(R (R Z7356 u13 13) u77 77),(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z522 27),(R Z4164 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z6823,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2269 108),Z7640,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3219⟩,⟨⟨Z731,(R Z4670 u112 112),Z731,Z731⟩,⟨Z1622,Z6982,Z1622,Z1622⟩,⟨Z2444,Z7803,Z2444,Z2444⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4844 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1890 101),Z7229,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2824⟩,⟨⟨Z300,(R (R Z3978 u8 8) u72 72),Z300,Z300⟩,⟨Z1232,(R Z5320 u112 112),Z1232,Z1232⟩,⟨(R u121 Z2102 121),(R (R Z7375 u13 13) u77 77),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u108 Z3094 108)⟩,⟨⟨Z576,Z4368,Z576,Z576⟩,⟨Z1509,Z6857,Z1509,Z1509⟩,⟨(R u101 Z2313 101),(R (R Z7683 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z776 u77 77),(R (R Z4755 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1648,(R (R Z7032 u52 52) u116 116),Z1648,Z1648⟩,⟨(R u121 Z2532 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1113 18),(R (R Z4874 u8 8) u72 72),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1934 101),(R (R Z7279 u52 52) u116 116),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u89 89),Z6723,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2148,(R (R Z7397 u13 13) u77 77),Z2148,Z2148⟩,Z3155⟩,⟨⟨(R u108 Z610 108),Z4512,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1541,Z6884,Z1541,Z1541⟩,⟨(R Z2355 u38 38),Z7739,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3281 56)⟩,⟨⟨Z815,(R (R Z4776 u8 8) u72 72),Z815,Z815⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7065 u13 13) u77 77),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2606,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R Z5066 u112 112),Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R (R Z7305 u13 13) u77 77),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨(R u27 Z1397 27),Z6761,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),(R (R Z7457 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3196⟩,⟨⟨Z710,(R Z4594 u112 112),Z710,Z710⟩,⟨(R u27 Z1571 27),(R (R Z6924 u13 13) u77 77),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2401,(R (R Z7772 u52 52) u116 116),Z2401,Z2401⟩,Z3322⟩,⟨⟨(R u18 Z909 18),(R (R Z4798 u8 8) u72 72),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1787,(R (R Z7148 u52 52) u116 116),Z1787,Z1787⟩,(R u37 (R u21 Z2719 21) 37),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),(R (R Z4826 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1851,(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),Z1851,Z1851⟩,(R Z2801 u120 120)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3873,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),Z5171,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2062 u72 72) u112 112) u120 120),(R (R Z7360 u13 13) u77 77),(R (R (R Z2062 u72 72) u112 112) u120 120),(R (R (R Z2062 u72 72) u112 112) u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z541 91),Z4196,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z6837,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7655,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3239⟩,⟨⟨Z742,Z4724,Z742,Z742⟩,⟨Z1630,Z7001,Z1630,Z1630⟩,⟨Z2451,Z7810,Z2451,Z2451⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1099 21),(R (R Z4850 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1894 101),(R (R Z7244 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2850⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3984 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5474 u112 112),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2117,(R (R Z7385 u13 13) u77 77),Z2117,Z2117⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z595 108),Z4434,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1518,Z6861,Z1518,Z1518⟩,⟨Z2330,(R (R Z7701 u52 52) u116 116),Z2330,Z2330⟩,Z3268⟩,⟨⟨Z784,(R (R Z4759 u8 8) u72 72),Z784,Z784⟩,⟨Z1652,Z7041,Z1652,Z1652⟩,⟨(R u18 Z2559 18),(R (R Z7849 u52 52) u116 116),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R (R (R Z4886 u8 8) u72 72) u112 112),Z1136,Z1136⟩,⟨(R u101 Z1938 101),(R (R Z7287 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u56 Z2875 56)⟩,⟨⟨Z460,(R (R Z4020 u8 8) u72 72),Z460,Z460⟩,⟨(R u27 Z1371 27),Z6729,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2157 108),Z7428,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3173⟩,⟨⟨Z682,(R Z4526 u112 112),Z682,Z682⟩,⟨Z1545,(R (R Z6897 u52 52) u116 116),Z1545,Z1545⟩,⟨(R Z2376 u112 112),Z7745,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3291⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R (R Z4782 u8 8) u72 72),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R Z1733 u38 38),(R (R Z7078 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2639,Z3545⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,⟨(R u21 Z1162 21),Z5086,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1986 101),(R (R Z7337 u13 13) u77 77),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,⟨(R u27 Z1401 27),(R (R Z6774 u13 13) u77 77),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2207,(R (R Z7475 u52 52) u116 116),Z2207,Z2207⟩,Z3200⟩,⟨⟨Z714,(R Z4622 u112 112),Z714,Z714⟩,⟨(R u91 Z1586 91),(R (R Z6929 u13 13) u77 77),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2407,(R (R Z7783 u52 52) u116 116),Z2407,Z2407⟩,Z3339⟩,⟨⟨(R u27 Z954 27),(R (R Z4803 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R (R Z7163 u52 52) u116 116),Z1801,Z1801⟩,(R u101 Z2734 101),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4832 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u108 Z1859 108),Z7191,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2805 u120 120)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3879,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u56 Z1208 56),(R Z5177 u112 112),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u57 Z2070 57),(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),Z4250,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z6844 u52 52) u116 116),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2281 37),(R (R Z7663 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3246⟩,⟨⟨Z758,(R (R Z4741 u8 8) u72 72),Z758,Z758⟩,⟨Z1635,Z7011,Z1635,Z1635⟩,⟨(R Z2460 u44 44),(R (R Z7833 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3410⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3741,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u21 Z1103 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1898 101),Z7256,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2855 u120 120)⟩,⟨⟨(R Z348 u72 72),(R (R Z3992 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨Z2135,(R (R Z7389 u13 13) u77 77),Z2135,Z2135⟩,(R u121 Z3132 121)⟩,⟨⟨Z602,(R Z4444 u112 112),Z602,Z602⟩,⟨Z1529,Z6872,Z1529,Z1529⟩,⟨Z2341,(R (R Z7723 u52 52) u116 116),Z2341,Z2341⟩,(R u56 Z3273 56)⟩,⟨⟨Z796,(R (R Z4763 u8 8) u72 72),Z796,Z796⟩,⟨Z1656,Z7050,Z1656,Z1656⟩,Z2584,Z3491⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4892 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1958,Z7292,Z1958,Z1958⟩,(R u56 (R Z2884 u52 52) 56)⟩,⟨⟨Z471,(R (R Z4026 u8 8) u72 72),Z471,Z471⟩,⟨(R u91 Z1381 91),(R (R Z6748 u13 13) u77 77),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2161,Z7434,Z2161,Z2161⟩,Z3181⟩,⟨⟨Z686,Z4546,Z686,Z686⟩,⟨(R u27 Z1554 27),Z6906,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2380,Z7757,Z2380,Z2380⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u18 Z894 18),(R (R Z4787 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1752,Z7116,Z1752,Z1752⟩,(R (R Z2645 u116 116) u123 123),Z3566⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3839,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,Z5102,Z1180,Z1180⟩,⟨(R u101 Z1996 101),(R (R Z7341 u13 13) u77 77),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z506,Z4098,Z506,Z506⟩,⟨(R u91 Z1421 91),Z6783,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2252 108),Z7480,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3204⟩,⟨⟨(R Z718 u77 77),Z4646,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1596 91),Z6936,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2430 u112 112),Z7788,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3353⟩,⟨⟨(R u91 Z971 91),(R (R Z4807 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,(R (R Z7167 u52 52) u116 116),Z1815,Z1815⟩,Z2753,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),(R (R Z4815 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1825,(R (R Z7173 u13 13) u77 77),Z1825,Z1825⟩,(R u56 Z2768 56)⟩,⟨⟨(R Z188 u72 72),Z3860,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1193,Z5137,Z1193,Z1193⟩,⟨Z2011,(R (R Z7351 u13 13) u77 77),Z2011,Z2011⟩,(R u57 Z2954 57)⟩,⟨⟨Z511,Z4144,Z511,Z511⟩,⟨(R u91 Z1426 91),(R (R Z6789 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),Z7486,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3209⟩,⟨⟨Z723,(R Z4664 u112 112),Z723,Z723⟩,⟨Z1618,Z6976,Z1618,Z1618⟩,⟨Z2438,(R (R Z7793 u52 52) u116 116),Z2438,Z2438⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u37 Z1885 37),Z7199,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2811 56)⟩,⟨⟨(R Z296 u72 72),Z3884,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1222 u8 8),Z5258,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2093 121),(R (R Z7372 u13 13) u77 77),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z565,(R Z4344 u112 112),Z565,Z565⟩,⟨Z1505,Z6851,Z1505,Z1505⟩,⟨(R u101 Z2304 101),(R (R Z7678 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z772 u77 77),(R (R Z4751 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1644,(R (R Z7027 u52 52) u116 116),Z1644,Z1644⟩,⟨(R u121 Z2519 121),(R (R Z7839 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1108 18),(R (R Z4866 u8 8) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1904 101),Z7269,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u1 Z408 1),(R (R Z4004 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z6715 u13 13) u77 77),Z1352,Z1352⟩,⟨(R u108 Z2144 108),(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z607 108),Z4468,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1538,(R (R Z6879 u52 52) u116 116),Z1538,Z1538⟩,⟨(R Z2351 u38 38),Z7735,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z803 u8 8),(R (R Z4769 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7062 u13 13) u77 77),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2592 u82 82),Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4903 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1969 37),(R (R Z7301 u13 13) u77 77),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z482,(R (R Z4042 u8 8) u72 72),Z482,Z482⟩,⟨Z1394,Z6758,Z1394,Z1394⟩,⟨(R (R Z2193 u44 44) u59 59),Z7445,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3193⟩,⟨⟨Z691,Z4570,Z691,Z691⟩,⟨(R u27 Z1565 27),(R (R Z6920 u13 13) u77 77),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2389,(R (R Z7765 u52 52) u116 116),Z2389,Z2389⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u18 (R Z905 u17 17) 18),(R (R Z4793 u8 8) u72 72),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1763,Z7137,Z1763,Z1763⟩,(R u37 (R u21 Z2710 21) 37),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R (R Z4823 u8 8) u72 72),Z995,Z995⟩,⟨(R u108 Z1846 108),(R (R Z7180 u13 13) u77 77),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2788⟩,⟨⟨(R Z192 u72 72),Z3864,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1197 u85 85),Z5163,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2059 u72 72) u112 112),(R (R Z7357 u13 13) u77 77),(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z528 27),Z4168,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1430 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7644,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R Z3233 u59 59)⟩,⟨⟨Z732,(R Z4672 u112 112),Z732,Z732⟩,⟨Z1626,Z6986,Z1626,Z1626⟩,⟨Z2445,(R (R Z7804 u52 52) u116 116),Z2445,Z2445⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4846 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1891 101),Z7233,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2843⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3979 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1238,Z5433,Z1238,Z1238⟩,⟨(R u121 Z2106 121),(R (R Z7376 u13 13) u77 77),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u108 Z3097 108)⟩,⟨⟨Z582,Z4390,Z582,Z582⟩,⟨Z1510,Z6858,Z1510,Z1510⟩,⟨(R u101 Z2316 101),(R (R Z7684 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3264⟩,⟨⟨Z777,(R (R Z4756 u8 8) u72 72),Z777,Z777⟩,⟨Z1649,(R (R Z7033 u52 52) u116 116),Z1649,Z1649⟩,⟨Z2541,(R (R Z7845 u52 52) u116 116),Z2541,Z2541⟩,Z3439⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u18 Z1114 18),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1935 101),Z7280,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z441 65),(R (R Z4012 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1357 u82 82) u89 89),Z6726,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u108 Z2154 108),Z7424,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3158⟩,⟨⟨(R u108 Z611 108),Z4514,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1542,Z6886,Z1542,Z1542⟩,⟨Z2362,Z7742,Z2362,Z2362⟩,(R u56 Z3282 56)⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4777 u8 8) u72 72) u112 112),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7067 u13 13) u77 77),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2616 u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z5067,Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R (R Z7333 u13 13) u77 77),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z491,Z4062,Z491,Z491⟩,⟨(R u27 Z1398 27),Z6762,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2201 108),Z7462,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3197⟩,⟨⟨Z711,(R Z4596 u112 112),Z711,Z711⟩,⟨(R u91 Z1580 91),(R (R Z6926 u13 13) u77 77),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2403,Z7773,Z2403,Z2403⟩,Z3326⟩,⟨⟨Z936,(R (R Z4800 u8 8) u72 72),Z936,Z936⟩,⟨Z1788,Z7150,Z1788,Z1788⟩,(R u37 (R u21 Z2720 21) 37),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R (R Z4827 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u108 Z1853 108),(R (R Z7185 u13 13) u77 77),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2802 u120 120)⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1201,(R Z5172 u112 112),Z1201,Z1201⟩,⟨(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R Z7361 u13 13) u77 77),(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R (R Z2063 u72 72) u112 112) u120 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z544 91),Z4202,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6839,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7656 u52 52) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3240⟩,⟨⟨(R Z747 u13 13),(R (R Z4733 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1631,(R (R Z7005 u52 52) u116 116),Z1631,Z1631⟩,⟨Z2455,(R (R Z7812 u52 52) u116 116),Z2455,Z2455⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1895 101),Z7246,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2852⟩,⟨⟨(R Z326 u5 5),(R (R Z3986 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5479,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2122,(R (R Z7386 u13 13) u77 77),Z2122,Z2122⟩,(R u57 Z3112 57)⟩,⟨⟨Z596,Z4438,Z596,Z596⟩,⟨Z1520,Z6869,Z1520,Z1520⟩,⟨Z2335,Z7703,Z2335,Z2335⟩,(R u56 Z3269 56)⟩,⟨⟨Z787,(R (R Z4760 u8 8) u72 72),Z787,Z787⟩,⟨Z1653,Z7043,Z1653,Z1653⟩,⟨(R u18 Z2560 18),(R (R Z7850 u52 52) u116 116),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,(R (R (R Z4887 u8 8) u72 72) u112 112),Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R (R Z7288 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u56 Z2879 56)⟩,⟨⟨Z463,(R (R (R Z4022 u8 8) u72 72) u112 112),Z463,Z463⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6732 u13 13) u77 77),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2158 108),Z7429,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3174⟩,⟨⟨Z683,(R Z4527 u112 112),Z683,Z683⟩,⟨Z1546,Z6898,Z1546,Z1546⟩,⟨(R Z2377 u112 112),Z7747,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3294⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z4783 u8 8) u72 72),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R Z1734 u38 38),Z7079,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2641 u116 116) u123 123),Z3550⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3830,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1163 21),Z5093,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1987 101),(R (R Z7338 u13 13) u77 77),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2946⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,⟨(R u27 Z1402 27),(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2214,Z7476,Z2214,Z2214⟩,Z3201⟩,⟨⟨Z715,Z4626,Z715,Z715⟩,⟨(R u91 Z1590 91),(R (R Z6930 u13 13) u77 77),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2420,Z7784,Z2420,Z2420⟩,Z3341⟩,⟨⟨(R u91 Z964 91),(R (R Z4804 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1812,Z7164,Z1812,Z1812⟩,(R u101 Z2738 101),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4833 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u108 Z1862 108),Z7192,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2806⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3880,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u56 Z1210 56),Z5180,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2074 57),(R (R Z7367 u13 13) u77 77),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z4252,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z6845,Z1500,Z1500⟩,⟨(R u37 Z2284 37),Z7665,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3251⟩,⟨⟨Z759,(R (R Z4745 u8 8) u72 72),Z759,Z759⟩,⟨Z1640,(R (R Z7012 u52 52) u116 116),Z1640,Z1640⟩,⟨(R u57 Z2490 57),Z7834,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1104 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1899 101),Z7260,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2856 u120 120)⟩,⟨⟨(R Z349 u72 72),(R (R Z3994 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u18 Z1324 18),Z5711,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2137,(R (R Z7390 u13 13) u77 77),Z2137,Z2137⟩,(R u121 Z3136 121)⟩,⟨⟨Z603,Z4448,Z603,Z603⟩,⟨Z1530,Z6873,Z1530,Z1530⟩,⟨Z2342,(R (R Z7727 u52 52) u116 116),Z2342,Z2342⟩,Z3274⟩,⟨⟨(R Z798 u8 8),(R (R Z4765 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1657,Z7051,Z1657,Z1657⟩,(R Z2588 u116 116),Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4896 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z7295 u13 13) u77 77),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2916 57)⟩,⟨⟨Z475,(R (R Z4028 u8 8) u72 72),Z475,Z475⟩,⟨(R u91 Z1387 91),Z6749,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2162,Z7438,Z2162,Z2162⟩,Z3186⟩,⟨⟨Z687,Z4550,Z687,Z687⟩,⟨(R u27 Z1558 27),Z6911,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2381 u112 112),(R (R Z7759 u52 52) u116 116),(R Z2381 u112 112),(R Z2381 u112 112)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u18 Z896 18),(R (R Z4788 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1759,Z7122,Z1759,Z1759⟩,(R Z2646 u123 123),Z3572⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3840,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1181,Z5126,Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R (R Z7343 u13 13) u77 77),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z507,Z4102,Z507,Z507⟩,⟨(R u91 Z1422 91),Z6784,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),Z7482,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3205⟩,⟨⟨(R Z719 u77 77),Z4648,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1597 91),Z6938,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2431 u112 112),Z7789,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3359⟩,⟨⟨(R u91 Z973 91),(R (R Z4810 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,(R (R Z7168 u52 52) u116 116),Z1817,Z1817⟩,(R u56 Z2755 56),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,(R (R Z4816 u8 8) u72 72),Z989,Z989⟩,⟨Z1831,(R (R Z7176 u13 13) u77 77),Z1831,Z1831⟩,Z2771⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1194,(R Z5158 u112 112),Z1194,Z1194⟩,⟨(R u56 Z2028 56),(R (R Z7353 u13 13) u77 77),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z515 27),Z4154,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1427 91),Z6820,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),Z7633,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3210⟩,⟨⟨Z724,(R Z4666 u112 112),Z724,Z724⟩,⟨Z1620,(R (R Z6978 u52 52) u116 116),Z1620,Z1620⟩,⟨Z2439,Z7794,Z2439,Z2439⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7200,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u56 Z2813 56)⟩,⟨⟨(R Z297 u72 72),(R (R Z3974 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1228,Z5259,Z1228,Z1228⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨Z566,Z4348,Z566,Z566⟩,⟨Z1506,(R (R Z6852 u52 52) u116 116),Z1506,Z1506⟩,⟨(R u101 Z2307 101),Z7680,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z773 u77 77),(R (R Z4752 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1646,Z7028,Z1646,Z1646⟩,⟨(R u121 Z2525 121),Z7840,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1111,Z1111⟩,⟨(R u101 Z1932 101),Z7270,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u56 Z2863 56)⟩,⟨⟨(R u1 Z415 1),(R (R Z4006 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1354 u82 82) u89 89),Z6716,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u108 Z2145 108),(R (R Z7395 u13 13) u77 77),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z608,Z4474,Z608,Z608⟩,⟨Z1539,(R (R Z6880 u52 52) u116 116),Z1539,Z1539⟩,⟨(R Z2353 u38 38),Z7736,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3279 56)⟩,⟨⟨Z806,(R (R Z4770 u8 8) u72 72),Z806,Z806⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7063 u13 13) u77 77),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2593 u82 82) u116 116),Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1151 21),Z5015,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z485,(R (R Z4044 u8 8) u72 72),Z485,Z485⟩,⟨(R u27 Z1395 27),Z6759,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7449 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3194⟩,⟨⟨Z708,Z4584,Z708,Z708⟩,⟨(R u27 Z1566 27),(R (R Z6921 u13 13) u77 77),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2392,Z7770,Z2392,Z2392⟩,Z3317⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R Z4796 u8 8) u72 72),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1765,Z7140,Z1765,Z1765⟩,(R u37 Z2714 37),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1001 18),(R (R Z4824 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1848,(R (R Z7182 u13 13) u77 77),Z1848,Z1848⟩,Z2797⟩,⟨⟨(R Z193 u72 72),Z3866,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1198 u85 85),(R Z5165 u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2060 u72 72) u120 120),(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z531 27),Z4182,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1456 21),Z6829,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7646,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R Z3234 u59 59)⟩,⟨⟨Z733,Z4686,Z733,Z733⟩,⟨Z1628,(R (R Z6988 u52 52) u116 116),Z1628,Z1628⟩,⟨Z2449,Z7806,Z2449,Z2449⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R Z4847 u8 8) u72 72),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1892 101),(R (R Z7234 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2845⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3980 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),Z5468,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2109 121),(R (R Z7383 u13 13) u77 77),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z588 u44 44),Z4426,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1511,(R (R Z6859 u52 52) u116 116),Z1511,Z1511⟩,⟨(R Z2325 u77 77),(R (R Z7693 u52 52) u116 116),(R Z2325 u77 77),(R Z2325 u77 77)⟩,Z3265⟩,⟨⟨Z778,(R (R Z4757 u8 8) u72 72),Z778,Z778⟩,⟨Z1650,Z7034,Z1650,Z1650⟩,⟨(R u18 Z2548 18),Z7846,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3757,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,(R (R Z4877 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1936 101),(R (R Z7283 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 Z2873 56)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4014 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z6727 u52 52) u116 116),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u108 Z2155 108),Z7425,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3168⟩,⟨⟨Z612,Z4518,Z612,Z612⟩,⟨Z1543,Z6890,Z1543,Z1543⟩,⟨Z2365,Z7743,Z2365,Z2365⟩,Z3283⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z4778 u8 8) u72 72),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1712,Z7071,Z1712,Z1712⟩,(R (R Z2619 u52 52) u59 59),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1160 21),Z5071,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),(R (R Z7334 u13 13) u77 77),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,⟨(R u27 Z1399 27),(R (R Z6767 u13 13) u77 77),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2203 108),Z7463,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3198⟩,⟨⟨Z712,Z4598,Z712,Z712⟩,⟨(R u91 Z1584 91),(R (R Z6927 u13 13) u77 77),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,Z7774,Z2404,Z2404⟩,Z3333⟩,⟨⟨(R u27 Z941 27),(R (R Z4801 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R (R Z7159 u52 52) u116 116),Z1791,Z1791⟩,(R u101 Z2729 101),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z4828 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u108 Z1855 108),(R (R Z7186 u13 13) u77 77),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2803 u120 120)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3875,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u56 Z1205 56),(R Z5175 u112 112),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2064,(R (R Z7364 u13 13) u77 77),Z2064,Z2064⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z546 91),Z4222,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1496 u77 77) u89 89),Z6840,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2276,Z7661,Z2276,Z2276⟩,Z3241⟩,⟨⟨Z755,(R (R Z4736 u8 8) u72 72),Z755,Z755⟩,⟨Z1632,Z7007,Z1632,Z1632⟩,⟨(R Z2456 u44 44),(R (R Z7813 u52 52) u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3401⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3724,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4854 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1896 101),(R (R Z7253 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2853 u120 120)⟩,⟨⟨Z346,(R (R Z3988 u8 8) u72 72),Z346,Z346⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5492 u112 112),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2126,(R (R Z7387 u13 13) u77 77),Z2126,Z2126⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z598 108),(R Z4442 u112 112),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1526,(R (R Z6870 u52 52) u116 116),Z1526,Z1526⟩,⟨Z2336,(R (R Z7708 u52 52) u116 116),Z2336,Z2336⟩,Z3270⟩,⟨⟨Z790,(R (R (R Z4761 u8 8) u72 72) u112 112),Z790,Z790⟩,⟨Z1654,Z7048,Z1654,Z1654⟩,⟨(R u18 Z2561 18),(R (R Z7851 u52 52) u116 116),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R (R (R Z4888 u8 8) u72 72) u112 112),Z1141,Z1141⟩,⟨(R u101 Z1940 101),(R (R Z7289 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u56 (R Z2881 u52 52) 56)⟩,⟨⟨Z466,(R (R (R Z4023 u8 8) u72 72) u112 112),Z466,Z466⟩,⟨(R u91 Z1379 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3178⟩,⟨⟨Z684,Z4532,Z684,Z684⟩,⟨Z1548,(R (R Z6901 u13 13) u77 77),Z1548,Z1548⟩,⟨(R Z2378 u112 112),(R (R Z7755 u52 52) u116 116),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3297⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R (R Z4785 u8 8) u72 72),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R Z1735 u38 38),Z7110,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2642 u116 116) u123 123),Z3563⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3833,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1164 21),(R Z5095 u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1988 101),(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z501,(R Z4094 u112 112),Z501,Z501⟩,⟨(R u27 Z1403 27),(R (R Z6776 u13 13) u77 77),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2222 u123 123),Z7477,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3202⟩,⟨⟨Z716,Z4630,Z716,Z716⟩,⟨(R u91 Z1591 91),(R (R Z6931 u13 13) u77 77),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,Z7785,Z2427,Z2427⟩,Z3351⟩,⟨⟨(R u91 Z967 91),(R (R Z4805 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,Z7165,Z1813,Z1813⟩,(R u101 Z2740 101),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u116 116),(R (R Z4835 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1867 u116 116),Z7194,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u56 Z2807 56)⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R u56 Z1214 56),Z5182,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u57 Z2076 57),(R (R Z7368 u13 13) u77 77),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3052⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z6847,Z1501,Z1501⟩,⟨(R u37 Z2287 37),(R (R Z7674 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3252⟩,⟨⟨Z760,(R (R Z4748 u8 8) u72 72),Z760,Z760⟩,⟨Z1641,Z7013,Z1641,Z1641⟩,⟨(R u57 Z2493 57),Z7836,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3743,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u21 Z1105 21),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1901 101),(R (R Z7261 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z350 u72 72),(R (R Z3996 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u18 Z1327 18),(R Z5732 u112 112),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R Z2140 u44 44),(R (R Z7391 u13 13) u77 77),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z604 108),Z4460,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1535,(R (R Z6874 u52 52) u116 116),Z1535,Z1535⟩,⟨Z2345,(R (R Z7728 u52 52) u116 116),Z2345,Z2345⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z799 u8 8),(R (R Z4766 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1658,(R (R Z7056 u13 13) u77 77),Z1658,Z1658⟩,(R (R Z2589 u82 82) u116 116),Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u85 85),(R (R Z4897 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z7296 u13 13) u77 77),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2917 57)⟩,⟨⟨Z478,(R (R Z4032 u8 8) u72 72),Z478,Z478⟩,⟨(R u91 Z1388 91),Z6754,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2168,(R (R Z7440 u52 52) u116 116),Z2168,Z2168⟩,Z3187⟩,⟨⟨Z688,(R Z4562 u112 112),Z688,Z688⟩,⟨(R u27 Z1559 27),(R (R Z6913 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2382,Z7760,Z2382,Z2382⟩,(R Z3313 u112 112)⟩,⟨⟨(R u18 Z898 18),(R (R Z4789 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1760,(R (R Z7124 u52 52) u116 116),Z1760,Z1760⟩,Z2700,Z3574⟩⟩,⟨⟨⟨Z182,Z3854,Z182,Z182⟩,⟨Z1182,(R Z5131 u112 112),Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R (R Z7347 u13 13) u77 77),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z508,Z4114,Z508,Z508⟩,⟨(R u91 Z1423 91),Z6785,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),(R (R Z7483 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3206⟩,⟨⟨(R Z720 u77 77),(R Z4650 u112 112),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1598 91),Z6940,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2432 u112 112),Z7790,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3372⟩,⟨⟨(R u91 Z977 91),(R (R Z4811 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,(R (R Z7169 u52 52) u116 116),Z1818,Z1818⟩,Z2758,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26484 ok26484)
