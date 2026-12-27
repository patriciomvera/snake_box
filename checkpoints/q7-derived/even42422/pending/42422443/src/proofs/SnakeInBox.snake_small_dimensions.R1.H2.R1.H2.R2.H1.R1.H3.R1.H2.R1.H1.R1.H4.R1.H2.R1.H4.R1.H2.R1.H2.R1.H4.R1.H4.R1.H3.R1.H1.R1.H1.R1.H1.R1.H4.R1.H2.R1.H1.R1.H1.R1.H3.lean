import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s18007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050654123114616) (lf 57349) (lf 57349)) (node (lf 483379) (lf 103363622961166) (lf 483379) (lf 483379)) (lf 123710025162911) (lf 115457138711704186634616894)) (node (node (lf 10738581644) (lf 8265105207707556298792) (lf 10738581644) (lf 10738581644)) (node (lf 35738221977629) (lf 8560136014899087638560) (lf 35738221977629) (lf 35738221977629)) (lf 62129454243941) (lf 3211535)) (node (node (lf 51129505521677) (lf 9150666049822886068324) (lf 51129505521677) (lf 51129505521677)) (node (lf 581641) (lf 120952453726256) (lf 581641) (lf 581641)) (lf 69826572574823) (lf 878307490654584856)) (node (node (lf 11342766243) (lf 999873890375827464) (lf 11342766243) (lf 11342766243)) (lf 1761367) (lf 16980582645) (lf 1135014320561684532))) (node (node (node (lf 1335435) (lf 8855446045267516456984) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 90169885884436) (lf 1515687) (lf 1515687)) (lf 70925010329681) (lf 70927023841377)) (node (node (lf 7822230218758660702340) (lf 8855301942174068244526) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 90165322530852) (lf 1564735) (lf 1564735)) (lf 8121098345) (lf 3506491)) (node (node (lf 122606352326811) (lf 12013830180) (lf 122606352326811) (lf 122606352326811)) (node (lf 1794255) (lf 8781695117560772362300) (lf 1794255) (lf 1794255)) (lf 8855513644349823500462) (lf 107215269134364)) (node (node (lf 128104447402121) (lf 693631313797922828) (lf 128104447402121) (lf 128104447402121)) (lf 991319) (lf 2023639) (lf 1144019867797536832))) (node (node (node (lf 9597689991) (lf 1008905279020367900) (lf 9597689991) (lf 9597689991)) (node (lf 8120705081) (lf 1153002877057892372) (lf 8120705081) (lf 8120705081)) (lf 123709958095008) (lf 70926620958785)) (node (node (lf 1253401) (lf 8265096213702441074752) (lf 1253401) (lf 1253401)) (node (lf 35738221944865) (lf 990882084149657636) (lf 35738221944865) (lf 35738221944865)) (lf 1080992019110461608) (lf 3211615)) (node (node (lf 10625756967207516209176) (lf 15570722920) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 6375989319) (lf 129757136912476) (lf 6375989319) (lf 6375989319)) (lf 111225898279995991730552880) (lf 878304193193394216)) (node (node (lf 7315365931) (lf 846753699786522636) (lf 7315365931) (lf 7315365931)) (lf 6376087579) (lf 16980599019) (lf 1035945575126450262))) (node (node (node (lf 1171595) (lf 1144050653250650140) (lf 1171595) (lf 1171595)) (node (lf 105016045559963) (lf 129752707727386) (lf 105016045559963) (lf 105016045559963)) (lf 134706081079461) (lf 141303956250849)) (node (node (lf 981886983751221386) (lf 9150593983432754987092) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 999907975236206634) (lf 1597507) (lf 1597507)) (lf 8389533805) (lf 3408249)) (node (node (lf 55528894308389) (lf 90169080578056) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916691) (lf 999920069864292432) (lf 14295916691) (lf 14295916691)) (lf 2007219) (lf 954870335063883822)) (node (node (lf 131404458745999) (lf 8117459182130410602508) (lf 131404458745999) (lf 131404458745999)) (lf 12839492374438441861148) (lf 139105067180253) (lf 1080989267981631588)))) (node (node (node (node (lf 548871) (lf 756688302966538264) (lf 548871) (lf 548871)) (node (lf 1466515) (lf 127552879132686) (lf 1466515) (lf 1466515)) (lf 140202699579551) (lf 141304358887615)) (node (node (lf 10403094675) (lf 9298167911833444024360) (lf 10403094675) (lf 10403094675)) (node (lf 4094074909) (lf 122056528871456) (lf 4094074909) (lf 4094074909)) (lf 66528037642343) (lf 3195157)) (node (node (lf 51131384569877) (lf 9372081028500401651824) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047094281) (lf 999920069864292400) (lf 7047094281) (lf 7047094281)) (lf 69826438291503) (lf 1008913529116033048)) (node (node (lf 11745419399) (lf 5682263784414951669772) (lf 11745419399) (lf 11745419399)) (lf 122609976533143) (lf 16980549861) (lf 954870336271843392))) (node (node (node (lf 1597603) (lf 864783491727163420) (lf 1597603) (lf 1597603)) (node (lf 1466535) (lf 1044916484390125588) (lf 1466535) (lf 1466535)) (lf 8657838173) (lf 70927023808577)) (node (node (lf 5838675991) (lf 9298167915131978907694) (lf 5838675991) (lf 5838675991)) (node (lf 8523341871) (lf 891802890870849572) (lf 8523341871) (lf 8523341871)) (lf 132506789404901) (lf 3547567)) (node (node (lf 122606352326799) (lf 1466410) (lf 122606352326799) (lf 122606352326799)) (node (lf 1925315) (lf 127556637229126) (lf 1925315) (lf 1925315)) (lf 62129856946257) (lf 123158389325852)) (node (node (lf 128105521160329) (lf 9445426597056309575692) (lf 128105521160329) (lf 128105521160329)) (lf 8120967253) (lf 141303956185273) (lf 1008922877850550356))) (node (node (node (lf 13355835527) (lf 1080980466318344220) (lf 13355835527) (lf 13355835527)) (node (lf 12416622745) (lf 8117288053041151606810) (lf 12416622745) (lf 12416622745)) (lf 15504023779) (lf 141304359002353)) (node (node (lf 88520954929289) (lf 9150593972437638709312) (lf 88520954929289) (lf 88520954929289)) (node (lf 96716463925156082222497824) (lf 5369102378) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1925227) (lf 3514795)) (node (node (lf 123708011454623) (lf 15973376110) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989263) (lf 130856782774366) (lf 6375989263) (lf 6375989263)) (lf 141303419347177) (lf 963877533915988008)) (node (node (lf 7315267621) (lf 7305757406889440149516) (lf 7315267621) (lf 7315267621)) (lf 14832853147) (lf 17114816731) (lf 1144031966183538774))) (node (node (node (lf 112159649513604) (lf 6862972514117985091624) (lf 112159649513604) (lf 112159649513604)) (node (lf 1126004373065261234) (lf 8560280126788628873242) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1892455) (lf 9482770506747171700960)) (node (node (lf 33537319477275) (lf 8855446079352376918102) (lf 33537319477275) (lf 33537319477275)) (node (lf 1859779) (lf 999920069864292394) (lf 1859779) (lf 1859779)) (lf 132507057823949) (lf 3187075)) (node (node (lf 125906229436579) (lf 9127149576) (lf 125906229436579) (lf 125906229436579)) (node (lf 8043744303020015894674) (lf 1153043558988234832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056403) (lf 1080971124630487086)) (node (node (lf 130854635823246) (lf 8560280119092047478796) (lf 130854635823246) (lf 130854635823246)) (lf 1135030266232520908) (lf 141304224719037) (lf 1080990367493259366)))) (node (node (node (node (lf 1204357) (lf 8855247886883911794712) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 5903651739295679725588) (lf 101716973625493) (lf 101716973625493)) (lf 9371950412022486253726) (lf 9445881521099734106334)) (node (node (lf 7748434236364146507923) (lf 8855473075661373751336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 140748226822176) (lf 139101174472891) (lf 139101174472891)) (lf 66527500754985) (lf 3490079)) (node (node (lf 34636831121435) (lf 891811141637423112) (lf 34636831121435) (lf 34636831121435)) (node (lf 876635) (lf 12617121852) (lf 876635) (lf 876635)) (lf 110621361578709332299202606) (lf 1080971123154092056)) (node (node (lf 26940786647049) (lf 7305577262904345001996) (lf 26940786647049) (lf 26940786647049)) (lf 1108007568553853078) (lf 16443547829) (lf 1026927930309902400))) (node (node (node (lf 9463472261) (lf 1116985074618007580) (lf 9463472261) (lf 9463472261)) (node (lf 2023615) (lf 9932767252) (lf 2023615) (lf 2023615)) (lf 8657838161) (lf 70926889590897)) (node (node (lf 10268893319) (lf 7084387492795500675124) (lf 10268893319) (lf 10268893319)) (node (lf 17114341567) (lf 108862657576996) (lf 17114341567) (lf 17114341567)) (lf 132506789404841) (lf 3178833)) (node (node (lf 122608365592719) (lf 1466416) (lf 122608365592719) (lf 122608365592719)) (node (lf 8634058124478226382986) (lf 14764703824) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 70926084202577) (lf 139651063988252)) (node (node (lf 3288686629) (lf 7305649320498383061004) (lf 3288686629) (lf 3288686629)) (lf 8120868889) (lf 1121531563521933496) (lf 1080980468130512980))) (node (node (node (lf 11342520455) (lf 1135030259721961500) (lf 11342520455) (lf 11342520455)) (node (lf 16711688377) (lf 103364428267546) (lf 16711688377) (lf 16711688377)) (lf 13134604257418583777378) (lf 141304358969569)) (node (node (lf 6789122479188201341064) (lf 9298239982621621616704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557171361) (lf 655402) (lf 106115557171361) (lf 106115557171361)) (lf 7449960491) (lf 3162479)) (node (node (lf 1008911880453079192) (lf 76974940848136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165199) (lf 140753058660456) (lf 13893165199) (lf 13893165199)) (lf 140753663525096) (lf 1035935127954047016)) (node (node (lf 4093943821) (lf 9395896332) (lf 4093943821) (lf 4093943821)) (lf 14698569883) (lf 2072701) (lf 1080987068958376032))) (node (node (node (lf 9961593105864873598986) (lf 8265006128515753967656) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548349) (lf 10737762336) (lf 1548349) (lf 1548349)) (lf 128108608413863) (lf 9482770504547611443392)) (node (node (lf 51129237069845) (lf 9150666047623862812768) (lf 51129237069845) (lf 51129237069845)) (node (lf 963883583311200390) (lf 13288128560) (lf 963883583311200390) (lf 963883583311200390)) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 810740302977712260) (lf 103363220307976) (lf 810740302977712260) (lf 810740302977712260)) (lf 121510330785941) (lf 1728691) (lf 878304193998700596)) (node (node (lf 35737416622121) (lf 6936714440123032567822) (lf 35737416622121) (lf 35737416622121)) (lf 69825364451359) (lf 139104664527069) (lf 1117024658312331376)))) (node (node (node (node (lf 1204359) (lf 8855392002071987912728) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759956) (lf 8117261028144852451348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332690051105) (lf 9408965512754617893054)) (node (node (lf 117110136316053) (lf 9372026945722454507560) (lf 117110136316053) (lf 117110136316053)) (node (lf 1135012671898730676) (lf 8191345248612301635616) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 62129454227497) (lf 3522857)) (node (node (lf 86441664369572614550798358) (lf 12013699092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1794253) (lf 129754989428796) (lf 1794253) (lf 1794253)) (lf 140203907735759) (lf 92368305192988)) (node (node (lf 89464347826474012186542088) (lf 5903651734897633214476) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5839167513) (lf 1040503) (lf 1116998270033264704))) (node (node (node (lf 11074117765) (lf 1116988373152940060) (lf 11074117765) (lf 11074117765)) (node (lf 3825639465) (lf 130851816718356) (lf 3825639465) (lf 3825639465)) (lf 123710025212065) (lf 70926889525313)) (node (node (lf 10671546503) (lf 9150593965840568942644) (lf 10671546503) (lf 10671546503)) (node (lf 12819226783) (lf 127554355527716) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3342673)) (node (node (lf 8191210140077751713934) (lf 1466448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436465223) (lf 15972810832) (lf 5436465223) (lf 5436465223)) (lf 70926084153425) (lf 1116999920575774750)) (node (node (lf 4093992997) (lf 891789696731267084) (lf 4093992997) (lf 4093992997)) (lf 991257) (lf 8389615675) (lf 1135023667417153620))) (node (node (node (lf 122891) (lf 1117024657037197340) (lf 122891) (lf 122891)) (node (lf 9150449853405299277976) (lf 108861986488346) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 130307766132963) (lf 141304358772929)) (node (node (lf 85232590957988797898440714) (lf 9372081002112122585152) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1153027620231151800) (lf 15838576682) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16846282987) (lf 3457393)) (node (node (lf 1017911383462019235) (lf 720650712538939400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1071978770998018190) (lf 999907975236288582) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2023669) (lf 1144021519011135528)) (node (node (lf 61026184060971) (lf 129751768203276) (lf 61026184060971) (lf 61026184060971)) (lf 51133398294557) (lf 114852675792889672658288700) (lf 1135030264486920288))) (node (node (node (lf 10805698701) (lf 7896161319033439420456) (lf 10805698701) (lf 10805698701)) (node (lf 68723570860085) (lf 990879885126139936) (lf 68723570860085) (lf 68723570860085)) (lf 9076870068535266394278) (lf 3195149)) (node (node (lf 18143888187405) (lf 9372063005305799114848) (lf 18143888187405) (lf 18143888187405)) (node (lf 663623) (lf 15570108464) (lf 663623) (lf 663623)) (lf 1135039063399366860) (lf 3473791)) (node (node (lf 1026919682161262724) (lf 122054918258696) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1098999269653364884) (lf 8121131061) (lf 1026927929504596020)) (node (node (lf 7583703081) (lf 78070694625294) (lf 7583703081) (lf 7583703081)) (lf 105785658228184424664121374) (lf 2089087) (lf 1144046256076603504))))) (node (node (node (node (node (lf 155653) (lf 1144050657881211000) (lf 155653) (lf 155653)) (node (lf 1482931) (lf 108861181181966) (lf 1482931) (lf 1482931)) (lf 140202833862815) (lf 141304358985967)) (node (node (lf 10738581640) (lf 9150548923247225389096) (lf 10738581640) (lf 10738581640)) (node (lf 68723839311925) (lf 108862389141536) (lf 68723839311925) (lf 68723839311925)) (lf 66527500755045) (lf 3293455)) (node (node (lf 51131384602653) (lf 9150666050922397696102) (lf 51131384602653) (lf 51131384602653)) (node (lf 7047012361) (lf 122052099571760) (lf 7047012361) (lf 7047012361)) (lf 62129856897071) (lf 954870333587488792)) (node (node (lf 11745435815) (lf 1044909887320621064) (lf 11745435815) (lf 11745435815)) (lf 6376054855) (lf 16712114405) (lf 1144021519816441908))) (node (node (node (lf 1597579) (lf 9150593950447406153752) (lf 1597579) (lf 1597579)) (node (lf 1515671) (lf 9932455956) (lf 1515671) (lf 1515671)) (lf 53332689952801) (lf 70927023841345)) (node (node (lf 954862087049461892) (lf 8855392014166615818286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592315) (lf 990882084149346340) (lf 4362592315) (lf 4362592315)) (lf 66528037642281) (lf 3522875)) (node (node (lf 88521357582479) (lf 16577232932) (lf 88521357582479) (lf 88521357582479)) (node (lf 1925327) (lf 13288210502) (lf 1925327) (lf 1925327)) (lf 9372026984762365821102) (lf 116557561364508)) (node (node (lf 101716168319113) (lf 8117261023746805940236) (lf 101716168319113) (lf 101716168319113)) (lf 712729) (lf 8658034793) (lf 1144021520621748288))) (node (node (node (lf 10134560903) (lf 864793387331960860) (lf 10134560903) (lf 10134560903)) (node (lf 8120639529) (lf 8191345242015231868948) (lf 8120639529) (lf 8120639529)) (lf 1153045214564941984) (lf 70926084087873)) (node (node (lf 18143619751945) (lf 8855392024062220468288) (lf 18143619751945) (lf 18143619751945)) (node (lf 70922862567473) (lf 103358119936042) (lf 70922862567473) (lf 70922862567473)) (lf 1117020816129425576) (lf 3277151)) (node (node (lf 10805829785) (lf 16577790056) (lf 10805829785) (lf 10805829785)) (node (lf 7449731143) (lf 130856648556636) (lf 7449731143) (lf 7449731143)) (lf 132507192107241) (lf 864783496760524840)) (node (node (lf 7315218445) (lf 9395634188) (lf 7315218445) (lf 7315218445)) (lf 14967087323) (lf 16980599003) (lf 1080981571400237142))) (node (node (node (lf 1269899) (lf 1144052852273938460) (lf 1269899) (lf 1269899)) (node (lf 138001528627387) (lf 130852219371546) (lf 138001528627387) (lf 138001528627387)) (lf 1099008067021611234) (lf 141303956250817)) (node (node (lf 8043618172539877081226) (lf 9298167936022699835476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 581699) (lf 120952453726250) (lf 581699) (lf 581699)) (lf 8389501029) (lf 3449251)) (node (node (lf 6778429477) (lf 7305649318299359805448) (lf 6778429477) (lf 6778429477)) (node (lf 14698602707) (lf 1071977664975962192) (lf 14698602707) (lf 14698602707)) (lf 2056439) (lf 1008913530592428078)) (node (node (lf 104465350049934) (lf 990868890010124300) (lf 104465350049934) (lf 104465350049934)) (lf 139103322218709) (lf 139105067180221) (lf 1117018065000661092)))) (node (node (node (node (lf 548883) (lf 1008889885857382424) (lf 548883) (lf 548883)) (node (lf 93091568025198314593337380) (lf 129751902421006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9371954918371161194702) (lf 141304358756543)) (node (node (lf 14161191059) (lf 8486529186987256873000) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 127554087092256) (lf 8389107765) (lf 8389107765)) (lf 7584161895) (lf 3162395)) (node (node (lf 51131384569869) (lf 9372081032898448162936) (lf 51131384569869) (lf 51131384569869)) (node (lf 860169) (lf 1044956066809086000) (lf 860169) (lf 860169)) (lf 110621361578709332567834702) (lf 1026927927625547800)) (node (node (lf 15503581351) (lf 5903624713299868942348) (lf 15503581351) (lf 15503581351)) (lf 1108007568553951430) (lf 16980549845) (lf 963877535526600768))) (node (node (node (lf 7158066364012550996100) (lf 1008898681950502940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466519) (lf 103364025614356) (lf 1466519) (lf 1466519)) (lf 70925010313297) (lf 70927023743073)) (node (node (lf 5838725143) (lf 9371954891426951331886) (lf 5838725143) (lf 5838725143)) (node (lf 12953575611) (lf 90165322580004) (lf 12953575611) (lf 12953575611)) (lf 136904835916005) (lf 3162443)) (node (node (lf 122608365609119) (lf 974890) (lf 122608365609119) (lf 122608365609119)) (node (lf 1925339) (lf 129755660517446) (lf 1925339) (lf 1925339)) (lf 62129856946225) (lf 131954482479132)) (node (node (lf 828755251310133384) (lf 87970325725196) (lf 828755251310133384) (lf 828755251310133384)) (lf 6510256153) (lf 1153058410315284712) (lf 1026937276360065108))) (node (node (node (lf 13355901063) (lf 1026943867054456860) (lf 13355901063) (lf 13355901063)) (node (lf 16711622837) (lf 90170288537626) (lf 16711622837) (lf 16711622837)) (lf 15504007331) (lf 141304359002337)) (node (node (lf 88520954912905) (lf 9298167925027583557696) (lf 88520954912905) (lf 88520954912905)) (node (lf 96718788228421268288241712) (lf 12616957994) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7449976939) (lf 3424613)) (node (node (lf 12953329817) (lf 16577839214) (lf 12953329817) (lf 12953329817)) (node (lf 7449731087) (lf 140752387571806) (lf 7449731087) (lf 7449731087)) (lf 132507124990184) (lf 1008898684836642856)) (node (node (lf 4094042125) (lf 8117414146134136815628) (lf 4094042125) (lf 4094042125)) (lf 14967070931) (lf 17114816699) (lf 1035951072684589152))) (node (node (node (lf 1171471) (lf 8264925063722461151272) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029082) (lf 8781641055673546145818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029942616135) (lf 9482770506747171700928)) (node (node (lf 51129505521691) (lf 9150593984532266614870) (lf 51129505521691) (lf 51129505521691)) (node (lf 6912925767) (lf 1071978764487606314) (lf 6912925767) (lf 6912925767)) (lf 139104396091597) (lf 3219847)) (node (node (lf 125906229469349) (lf 74772159741960) (lf 125906229469349) (lf 125906229469349)) (node (lf 6241820755) (lf 9445732885811436437596) (lf 6241820755) (lf 6241820755)) (lf 2056371) (lf 1116999921649516590)) (node (node (lf 1071961176664227982) (lf 9445723834631716569100) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1135028616763703500) (lf 141304224653533) (lf 1117019164512288870)))) (node (node (node (node (lf 1335429) (lf 8855301930079440338968) (lf 1335429) (lf 1335429)) (node (lf 103915996881045) (lf 6936669407425293664276) (lf 103915996881045) (lf 103915996881045)) (lf 6510338141) (lf 9445881521099734106302)) (node (node (lf 1220629) (lf 9150620980841263448104) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 990879885126402080) (lf 139101174472885) (lf 139101174472885)) (lf 7047274537) (lf 3277089)) (node (node (lf 52229017165851) (lf 12013633548) (lf 52229017165851) (lf 52229017165851)) (node (lf 12175328519692063621130) (lf 120958896275516) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203907735787) (lf 1116999920173121560)) (node (node (lf 57727649128485) (lf 666609716033650700) (lf 57727649128485) (lf 57727649128485)) (lf 6510272597) (lf 16443416757) (lf 1035935129564659776))) (node (node (node (lf 10000343173) (lf 864786790262095900) (lf 10000343173) (lf 10000343173)) (node (lf 1368215) (lf 120956211920916) (lf 1368215) (lf 1368215)) (lf 6510223393) (lf 70926889590881)) (node (node (lf 14429659287) (lf 9297996781644673400884) (lf 14429659287) (lf 14429659287)) (node (lf 12819325103) (lf 11006509092) (lf 12819325103) (lf 12819325103)) (lf 136904835915945) (lf 3211601)) (node (node (lf 8191075032088930599054) (lf 2023472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15906611405) (lf 14898937936) (lf 15906611405) (lf 15906611405)) (lf 70926084202545) (lf 878294296917508126)) (node (node (lf 4094042155) (lf 76969035513868) (lf 4094042155) (lf 4094042155)) (lf 991329) (lf 1153058410315186360) (lf 1080980466318344259))) (node (node (node (lf 11342651529) (lf 1144037459110920220) (lf 11342651529) (lf 11342651529)) (node (lf 12416524441) (lf 8117414153830718210074) (lf 12416524441) (lf 12416524441)) (lf 107598678076773038304280612) (lf 141304358969537)) (node (node (lf 828750302635278484) (lf 9372026958916594040896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 141300197728417) (lf 14764703786) (lf 141300197728417) (lf 141300197728417)) (lf 16040960235) (lf 3260783)) (node (node (lf 11208532131) (lf 639585919246123016) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 130857722298476) (lf 16040845519) (lf 16040845519)) (lf 958563) (lf 1080971124227833896)) (node (node (lf 7315365901) (lf 120955675049996) (lf 7315365901) (lf 7315365901)) (lf 16846119067) (lf 70926889361469) (lf 1117015862219309152))) (node (node (node (lf 11745353871) (lf 8855301938875533361192) (lf 11745353871) (lf 11745353871)) (node (lf 35738222026805) (lf 1071944679626719264) (lf 35738222026805) (lf 35738222026805)) (lf 131407143526599) (lf 9482761497348356702400)) (node (node (lf 33537051025421) (lf 9298240000213807661152) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035941177349128326) (lf 655408) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1080994218402152652) (lf 3359103)) (node (node (lf 1026919682362613922) (lf 108860778528776) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 134705007206549) (lf 9224480056518695862450) (lf 878307492533633076)) (node (node (lf 62125695688745) (lf 90169483231246) (lf 62125695688745) (lf 62125695688745)) (lf 69825364418591) (lf 139104664527037) (lf 1117024662070427760)))) (node (node (node (node (lf 1335431) (lf 9150539907251877609496) (lf 1335431) (lf 1335431)) (node (lf 9002839869819446395028) (lf 9445426601454356086804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338129) (lf 2105473)) (node (node (lf 810731505810817156) (lf 9298275998224501112872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551351550138) (lf 9445723845626832846880) (lf 138551351550138) (lf 138551351550138)) (lf 8121032805) (lf 3391797)) (node (node (lf 86441664369572614550765582) (lf 12013748250) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1925325) (lf 140750105870396) (lf 1925325) (lf 1925325)) (lf 140203907735727) (lf 107213658325020)) (node (node (lf 89464347826477860678582280) (lf 6936669403027247153164) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 794711) (lf 2040055) (lf 1116999922857476160))) (node (node (node (lf 11074183301) (lf 1135002771930857500) (lf 11074183301) (lf 11074183301)) (node (lf 8120639541) (lf 8117459186528457113620) (lf 8120639541) (lf 8120639541)) (lf 141302345490593) (lf 70926889394241)) (node (node (lf 14429708439) (lf 9298167918430513791028) (lf 14429708439) (lf 14429708439)) (node (lf 17114325167) (lf 129753378816036) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3195229)) (node (node (lf 1318945) (lf 2023504) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 17180917840) (lf 6376005711) (lf 6376005711)) (lf 70926084153393) (lf 783718703467708456)) (node (node (lf 2885984269) (lf 76971182997516) (lf 2885984269) (lf 2885984269)) (lf 1794139) (lf 8523833403) (lf 1144030866671910996))) (node (node (node (lf 221195) (lf 1135039055815114780) (lf 221195) (lf 221195)) (node (lf 33539064422427) (lf 10335420442) (lf 33539064422427) (lf 33539064422427)) (lf 130307497681061) (lf 141304224751841)) (node (node (lf 837756402512576650) (lf 8265105231896812109908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1153027620231151776) (lf 15972810794) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1941613) (lf 3482023)) (node (node (lf 1351717) (lf 738665108498317320) (lf 1351717) (lf 1351717)) (node (lf 1513271053890756686) (lf 1071965570347958342) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056437) (lf 878300895061114926)) (node (node (lf 61026184060943) (lf 130851279847436) (lf 61026184060943) (lf 61026184060943)) (lf 53332555767837) (lf 141304224768237) (lf 1144037459983581280))) (node (node (node (lf 10805698697) (lf 8265096200508301541416) (lf 10805698697) (lf 10805698697)) (node (lf 4094124061) (lf 999887084515098656) (lf 4094124061) (lf 4094124061)) (lf 9076843046387410583718) (lf 3260685)) (node (node (lf 33537319477269) (lf 9372081019704308629600) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047094343) (lf 15838576688) (lf 7047094343) (lf 7047094343)) (lf 1957999) (lf 3277185)) (node (node (lf 1026919682362613892) (lf 127552476479496) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 134154714497172) (lf 8389566565) (lf 1035935128759353396)) (node (node (lf 7583834161) (lf 990869989521440782) (lf 7583834161) (lf 7583834161)) (lf 105785658228184424395685918) (lf 70927023726687) (lf 1144046259834699888))))) (node (node (node (node (node (lf 548869) (lf 1144052853146370172) (lf 548869) (lf 548869)) (node (lf 1532083) (lf 9530114062) (lf 1532083) (lf 1532083)) (lf 140202699612375) (lf 141304358985951)) (node (node (lf 10738565256) (lf 8855446054063609479208) (lf 10738565256) (lf 10738565256)) (node (lf 4362575901) (lf 10738073632) (lf 4362575901) (lf 4362575901)) (lf 7047274597) (lf 3326223)) (node (node (lf 33537050976269) (lf 9298276037806919712880) (lf 33537050976269) (lf 33537050976269)) (node (lf 860241) (lf 127550328799280) (lf 860241) (lf 860241)) (lf 69826572574767) (lf 963877532842246168)) (node (node (lf 15503532199) (lf 6051171644292049518604) (lf 15503532199) (lf 15503532199)) (lf 122609976631495) (lf 16712114389) (lf 878307492936286266))) (node (node (node (lf 1335443) (lf 783718697226534940) (lf 1335443) (lf 1335443)) (node (lf 2023609) (lf 891794094777778196) (lf 2023609) (lf 2023609)) (lf 70925010329633) (lf 70927023808625)) (node (node (lf 954862087250813060) (lf 8855446057362144362542) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523358271) (lf 1062939679261016100) (lf 8523358271) (lf 8523358271)) (lf 7584161833) (lf 3350935)) (node (node (lf 122606352326807) (lf 891811143516471332) (lf 122606352326807) (lf 122606352326807)) (node (lf 1695883) (lf 120959567364166) (lf 1695883) (lf 1695883)) (lf 9372022478413690945710) (lf 117660831105052)) (node (node (lf 128105521160357) (lf 8191048000041778364428) (lf 128105521160357) (lf 128105521160357)) (lf 8120885273) (lf 113643749955258445950943288) (lf 963886881576763476))) (node (node (node (lf 11208302727) (lf 1008908577555300380) (lf 11208302727) (lf 11208302727)) (node (lf 12953526453) (lf 9445723839029763080212) (lf 12953526453) (lf 12953526453)) (lf 140752589652128) (lf 116061638510497148122693696)) (node (node (lf 2214797333) (lf 9150539929242110165056) (lf 2214797333) (lf 2214797333)) (node (lf 70922862567457) (lf 393258) (lf 70922862567457) (lf 70922862567457)) (lf 1117024664621465768) (lf 3318163)) (node (node (lf 12953329823) (lf 15839158380) (lf 12953329823) (lf 12953329823)) (node (lf 5302181903) (lf 127558247841886) (lf 5302181903) (lf 5302181903)) (lf 141303419363565) (lf 878307491728326696)) (node (node (lf 4094042149) (lf 891789696731316236) (lf 4094042149) (lf 4094042149)) (lf 14832853203) (lf 16980598971) (lf 1117010368419266646))) (node (node (node (lf 1155085) (lf 6862945487022662680606) (lf 1155085) (lf 1155085)) (node (lf 138001394393243) (lf 990876586591518746) (lf 138001394393243) (lf 138001394393243)) (lf 1099005867797004452) (lf 141303956119745)) (node (node (lf 18143888236565) (lf 9150666041026793046100) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630403) (lf 127550328799274) (lf 1630403) (lf 1630403)) (lf 139104396091627) (lf 3473785)) (node (node (lf 99517145063587) (lf 738665111048454152) (lf 99517145063587) (lf 99517145063587)) (node (lf 14430134419) (lf 1153042459476590672) (lf 14430134419) (lf 14430134419)) (lf 2023635) (lf 1035935128356700206)) (node (node (lf 130854635823270) (lf 1071933684510752780) (lf 130854635823270) (lf 130854635823270)) (lf 1008927827197329612) (lf 141304224719085) (lf 1135032463510175844)))) (node (node (node (node (lf 1106053) (lf 1080947480969052184) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337364) (lf 130851414065166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8265145767599913156766) (lf 140204578824415)) (node (node (lf 10403111059) (lf 8855464068462118993960) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810909) (lf 129753110380576) (lf 68723570810909) (lf 68723570810909)) (lf 62129454243881) (lf 3195163)) (node (node (lf 1302559) (lf 12013600776) (lf 1302559) (lf 1302559)) (node (lf 745551) (lf 1071984262045827120) (lf 745551) (lf 745551)) (lf 110620845065368920025317422) (lf 1035935126880305176)) (node (node (lf 8486285992611741450374) (lf 6936642381429482881036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108007568553951382) (lf 16980549813) (lf 1008911878976176192))) (node (node (node (lf 1409392645) (lf 1035920280117379100) (lf 1409392645) (lf 1409392645)) (node (lf 1564839) (lf 8117414150532183326740) (lf 1564839) (lf 1564839)) (lf 53332555735073) (lf 70927023743041)) (node (node (lf 10268893331) (lf 9150666020136072118318) (lf 10268893331) (lf 10268893331)) (node (lf 12953575599) (lf 103365099356196) (lf 12953575599) (lf 12953575599)) (lf 128108608659625) (lf 3195211)) (node (node (lf 105014032031887) (lf 2023466) (lf 105014032031887) (lf 105014032031887)) (node (lf 1794187) (lf 130855172161606) (lf 1794187) (lf 1794187)) (lf 70926084202601) (lf 136348770959388)) (node (node (lf 1044928033423917192) (lf 8117288045344570212364) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 991317) (lf 9445854497302812360888) (lf 1035944475614822484))) (node (node (node (lf 13356032135) (lf 1080987063388209180) (lf 13356032135) (lf 13356032135)) (node (lf 12953526441) (lf 10335109146) (lf 12953526441) (lf 12953526441)) (lf 8634112179769926238370) (lf 141304359002305)) (node (node (lf 101715094446217) (lf 9371954901322555981888) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421857) (lf 891816085010481194) (lf 106115691421857) (lf 106115691421857)) (lf 7315742763) (lf 3457381)) (node (node (lf 15100813465) (lf 122057803939920) (lf 15100813465) (lf 15100813465)) (node (lf 14966972615) (lf 129757942218856) (lf 14966972615) (lf 14966972615)) (lf 140753663541484) (lf 1008913530189774888)) (node (node (lf 7315365937) (lf 8560136003903971360780) (lf 7315365937) (lf 7315365937)) (lf 16846151899) (lf 16846119099) (lf 1080987065200279648))) (node (node (node (lf 9961593097067773902854) (lf 8264952085320225423400) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1126003273486450842) (lf 9445777885523826507802) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 128108608643271) (lf 9482770506747171569856)) (node (node (lf 15944730714125) (lf 9150612004428334268512) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044231) (lf 1153049056546455594) (lf 127008023044231) (lf 127008023044231)) (lf 139104127590605) (lf 3391869)) (node (node (lf 125905424130181) (lf 9127198728) (lf 125905424130181) (lf 125905424130181)) (node (lf 7852499029) (lf 9445777921807710224476) (lf 7852499029) (lf 7852499029)) (lf 1859795) (lf 1135014320159031342)) (node (node (lf 3288719401) (lf 81373390077966) (lf 3288719401) (lf 3288719401)) (lf 1135030266232471756) (lf 141304224653501) (lf 1135033563021803622)))) (node (node (node (node (lf 1597573) (lf 7896161310237346398232) (lf 1597573) (lf 1597573)) (node (lf 134702859460773) (lf 84672327663636) (lf 134702859460773) (lf 134702859460773)) (lf 53332690051153) (lf 9445881521099733975230)) (node (node (lf 46732801155093) (lf 9150666016837537234984) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565801365684) (lf 999887084515360800) (lf 105565801365684) (lf 105565801365684)) (lf 66528037642341) (lf 3326241)) (node (node (lf 52229017165839) (lf 16577036300) (lf 52229017165839) (lf 52229017165839)) (node (lf 1695949) (lf 122058407919676) (lf 1695949) (lf 1695949)) (lf 140203907735783) (lf 1135014318682636312)) (node (node (lf 57727112224777) (lf 8117234002149041668108) (lf 57727112224777) (lf 57727112224777)) (lf 712789) (lf 9298276040562678857908) (lf 1080969473014235200))) (node (node (node (lf 11074084997) (lf 1008901980485435420) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361316282518) (lf 127553281785876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010214945) (lf 70926889590849)) (node (node (lf 10671546515) (lf 8265006135112823734324) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 120957285662756) (lf 12819325087) (lf 12819325087)) (lf 136905372803301) (lf 3260753)) (node (node (lf 8191210140627843104910) (lf 13289021510) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14832738445) (lf 15570108496) (lf 14832738445) (lf 14832738445)) (lf 62129856716849) (lf 783713205909569566)) (node (node (lf 3288686605) (lf 846753699786473484) (lf 3288686605) (lf 3288686605)) (lf 794649) (lf 2056315) (lf 1080980471888609364))) (node (node (node (lf 756688309476966532) (lf 1080990361923141660) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16711622825) (lf 8560136011600552755226) (lf 16711622825) (lf 16711622825)) (lf 13134568226422340206628) (lf 141304358904033)) (node (node (lf 32437673631771) (lf 9298276011418640646208) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695649) (lf 14898937898) (lf 141300197695649) (lf 141300197695649)) (lf 15906726115) (lf 3285391)) (node (node (lf 15235063971) (lf 6051225685288554807304) (lf 15235063971) (lf 15235063971)) (node (lf 14966972559) (lf 140753327095916) (lf 14966972559) (lf 14966972559)) (lf 1007715) (lf 1116999921246863400)) (node (node (lf 1433647) (lf 122055186694156) (lf 1433647) (lf 1433647)) (lf 9224371956933029675162) (lf 68726792364093) (lf 1117015865977405536))) (node (node (node (lf 7600842271574514024582) (lf 9150449844055423057960) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362575931) (lf 10737811488) (lf 4362575931) (lf 4362575931)) (lf 131407143297191) (lf 3547567)) (node (node (lf 51129237069837) (lf 9372026976508780085344) (lf 51129237069837) (lf 51129237069837)) (node (lf 1035945575395639430) (lf 14764703792) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135039063399416012) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 9127460872) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 134155184283858) (lf 8389599349) (lf 963877534721294388)) (node (node (lf 62126769446959) (lf 846754799298101262) (lf 62126769446959) (lf 62126769446959)) (lf 105785658228184424664186958) (lf 139104127525053) (lf 1135039056821846128)))) (node (node (node (node (lf 1597575) (lf 8265105198911463276568) (lf 1597575) (lf 1597575)) (node (lf 1515699) (lf 87970862596116) (lf 1515699) (lf 1515699)) (lf 8657838175) (lf 70927023841401)) (node (node (lf 954846693886673028) (lf 9372080988917983051816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551150198964) (lf 9445732852826087604256) (lf 138551150198964) (lf 138551150198964)) (lf 66527500738601) (lf 3424565)) (node (node (lf 88521357615255) (lf 98416626106394) (lf 88521357615255) (lf 88521357615255)) (node (lf 1679499) (lf 8560280145480326545468) (lf 1679499) (lf 1679499)) (lf 140203773452463) (lf 107214061027356)) (node (node (lf 92919941079177) (lf 84671790792716) (lf 92919941079177) (lf 92919941079177)) (lf 8120967255) (lf 2089207) (lf 1135012668542779456))) (node (node (node (lf 1006706695) (lf 837768490630152220) (lf 1006706695) (lf 1006706695)) (node (lf 4362543145) (lf 990873288056635412) (lf 4362543145) (lf 4362543145)) (lf 141302345474209) (lf 70926621089889)) (node (node (lf 14429642887) (lf 9298023806540972556346) (lf 14429642887) (lf 14429642887)) (node (lf 17114325151) (lf 130852890460196) (lf 17114325151) (lf 17114325151)) (lf 1117024664621465828) (lf 3277149)) (node (node (lf 10625756950164884652056) (lf 14765416540) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7449747535) (lf 122060555403356) (lf 7449747535) (lf 7449747535)) (lf 62129454063665) (lf 878297596123529256)) (node (node (lf 7315218469) (lf 1062926485121482764) (lf 7315218469) (lf 7315218469)) (lf 6376104027) (lf 8255266875) (lf 1008923977362178134))) (node (node (node (lf 352267) (lf 1144046255204073500) (lf 352267) (lf 352267)) (node (lf 94905178124558541550665770) (lf 120956614574106) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 134706081112293) (lf 141304224751809)) (node (node (lf 981871590588432522) (lf 9150548947436481200212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027620231119008) (lf 17180917802) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 68727060930661) (lf 3539315)) (node (node (lf 3557105701) (lf 738665108900970504) (lf 3557105701) (lf 3557105701)) (node (lf 14430150867) (lf 8707863110767084290118) (lf 14430150867) (lf 14430150867)) (lf 2007267) (lf 864786795295408174)) (node (node (lf 61026049810447) (lf 140746884644876) (lf 61026049810447) (lf 61026049810447)) (lf 68725718556701) (lf 141304224768221) (lf 1144037463741677664))) (node (node (node (lf 10805682313) (lf 8855392010868080934952) (lf 10805682313) (lf 10805682313)) (node (lf 8389107771) (lf 103364830920736) (lf 8389107771) (lf 8389107771)) (lf 9076870067985174806694) (lf 3326221)) (node (node (lf 51129505521685) (lf 8855473108646722584676) (lf 51129505521685) (lf 51129505521685)) (node (lf 5436399625) (lf 15972810800) (lf 5436399625) (lf 5436399625)) (lf 69826572574827) (lf 3309953)) (node (node (lf 1368103) (lf 129751499767816) (lf 1368103) (lf 1368103)) (lf 1098999269653364884) (lf 8389566517) (lf 1080971125033140276)) (node (node (lf 62126769446953) (lf 9529851918) (lf 62126769446953) (lf 62126769446953)) (lf 123710025195735) (lf 69827243663455) (lf 1135043454868357240))))) (node (node (node (node (node (lf 155655) (lf 1144052856904466556) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 120955809267726) (lf 1466531) (lf 1466531)) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 10134659219) (lf 9150593959243499175976) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 120957017227296) (lf 8389140541) (lf 8389140541)) (lf 57731273498665) (lf 3178773)) (node (node (lf 51129237020685) (lf 9372063014101892137072) (lf 51129237020685) (lf 51129237020685)) (node (lf 663561) (lf 130849266335792) (lf 663561) (lf 663561)) (lf 69826438324271) (lf 1008889888743620632)) (node (node (lf 15503515811) (lf 78074720927756) (lf 15503515811) (lf 15503515811)) (lf 118211661586583) (lf 16712114357) (lf 1135014320964337722))) (node (node (node (lf 1597587) (lf 837761893560287260) (lf 1597587) (lf 1597587)) (node (lf 1564851) (lf 9932505108) (lf 1564851) (lf 1564851)) (lf 6510321745) (lf 70927023808609)) (node (node (lf 1237015) (lf 9150593962542034059310) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 11006246948) (lf 4228341791) (lf 4228341791)) (lf 8121032745) (lf 3408193)) (node (node (lf 105014166282383) (lf 417834) (lf 105014166282383) (lf 105014166282383)) (node (lf 1794243) (lf 122059079008326) (lf 1794243) (lf 1794243)) (lf 1974385) (lf 123154631229468)) (node (node (lf 128104447385737) (lf 8559982881516640485388) (lf 128104447385737) (lf 128104447385737)) (lf 794709) (lf 141303956283625) (lf 1008922874092453972))) (node (node (node (lf 13355786375) (lf 1008911876090232860) (lf 13355786375) (lf 13355786375)) (node (lf 12416622761) (lf 87971265249306) (lf 12416622761) (lf 12416622761)) (lf 6913040483) (lf 141304359002361)) (node (node (lf 84122774184073) (lf 8855446067257749012544) (lf 84122774184073) (lf 84122774184073)) (node (lf 70922862469153) (lf 108856349163562) (lf 70922862469153) (lf 70922862469153)) (lf 1117024664621449384) (lf 3342687)) (node (node (lf 15100813471) (lf 16577822828) (lf 15100813471) (lf 15100813471)) (node (lf 7449862223) (lf 129757271130206) (lf 7449862223) (lf 7449862223)) (lf 141303419363561) (lf 954870334661230632)) (node (node (lf 3288637453) (lf 103363488743436) (lf 3288637453) (lf 3288637453)) (lf 16846135515) (lf 17114816747) (lf 1135024766928781398))) (node (node (node (lf 1206980094170578948) (lf 8855446048566051340318) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 855787295844221082) (lf 8191345245313766752282) (lf 855787295844221082) (lf 855787295844221082)) (lf 1099008066820260004) (lf 141303419248833)) (node (node (lf 18143888236557) (lf 9298276022413756923988) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728707) (lf 129749620490282) (lf 1728707) (lf 1728707)) (lf 139104396091621) (lf 3539321)) (node (node (lf 125905424130211) (lf 846751500763217928) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698569875) (lf 1071978764487606352) (lf 14698569875) (lf 14698569875)) (lf 2056419) (lf 1080959575597277230)) (node (node (lf 130853629116558) (lf 8191345237617185357836) (lf 130853629116558) (lf 130853629116558)) (lf 1135030266232520916) (lf 141304224719069) (lf 1144039662764933220)))) (node (node (node (node (lf 1138821) (lf 8855220865286147522584) (lf 1138821) (lf 1138821)) (node (lf 103916265447589) (lf 990869989521752078) (lf 103916265447589) (lf 103916265447589)) (lf 9371954918371161129118) (lf 140203773386943)) (node (node (lf 14161207443) (lf 9150611973642008690728) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187765) (lf 130852622024736) (lf 106115557187765) (lf 106115557187765)) (lf 8121032807) (lf 3440927)) (node (node (lf 18144022454287) (lf 16577003528) (lf 18144022454287) (lf 18144022454287)) (node (lf 876623) (lf 108864268189756) (lf 876623) (lf 876623)) (lf 110621361578709332567638062) (lf 1080947482781679640)) (node (node (lf 1384489) (lf 81373255860236) (lf 1384489) (lf 1384489)) (lf 1108003719927611542) (lf 16443547861) (lf 1008913531800387648))) (node (node (node (lf 2483134469) (lf 1080956277062172700) (lf 2483134469) (lf 2483134469)) (node (lf 1564823) (lf 8560136008302017871892) (lf 1564823) (lf 1564823)) (lf 70925010313249) (lf 70927023611969)) (node (node (lf 10671562903) (lf 9372026949020989390894) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 7305757420083579682852) (lf 12953575583) (lf 12953575583)) (lf 136905372803303) (lf 3342667)) (node (node (lf 122606218043535) (lf 12013142058) (lf 122606218043535) (lf 122606218043535)) (node (lf 1925259) (lf 140750776959046) (lf 1925259) (lf 1925259)) (lf 62129856913489) (lf 136352529055772)) (node (node (lf 1044936279962452104) (lf 90169349013516) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 696345) (lf 1153058410315284664) (lf 1080980466318344203))) (node (node (node (lf 1122313) (lf 1117015860944044060) (lf 1122313) (lf 1122313)) (node (lf 12953526425) (lf 10335158298) (lf 12953526425) (lf 12953526425)) (lf 1876069) (lf 141304358969585)) (node (node (lf 101715631349897) (lf 9150666030031676768320) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197744801) (lf 13288128554) (lf 141300197744801) (lf 141300197744801)) (lf 7449960547) (lf 3539301)) (node (node (lf 15101075617) (lf 129754385449040) (lf 15101075617) (lf 15101075617)) (node (lf 16040714439) (lf 130857453863016) (lf 16040714439) (lf 16040714439)) (lf 140753663541480) (lf 1026927928699289640)) (node (node (lf 7315267597) (lf 108861046964236) (lf 7315267597) (lf 7315267597)) (lf 14967070875) (lf 9372081034554964132026) (lf 1080987063388209219))) (node (node (node (lf 9961593105863866925062) (lf 8855247895680004816936) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1126004372998078618) (lf 90170691190816) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407277777095) (lf 9482770506746634698944)) (node (node (lf 33537051025429) (lf 8855473106447699329120) (lf 33537051025429) (lf 33537051025429)) (node (lf 1035945575865442498) (lf 12616958000) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 125906229436549) (lf 74772159791112) (lf 125906229436549) (lf 125906229436549)) (lf 6241820693) (lf 1859763) (lf 1144021519413788718)) (node (node (lf 4362477615) (lf 738668407033200654) (lf 4362477615) (lf 4362477615)) (lf 1826911) (lf 141304224522429) (lf 1144040762276560998)))) (node (node (node (node (lf 1138823) (lf 8265096191712208519192) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759972) (lf 7305604288900155785236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 70925010329693) (lf 9445881518900173848766)) (node (node (lf 83418980732527781374738436) (lf 9298239969427482083368) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1135012671898730676) (lf 1153009474127659040) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 7584161893) (lf 3457321)) (node (node (lf 52228882915343) (lf 98415820800014) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679555) (lf 127555966140476) (lf 1679555) (lf 1679555)) (lf 132507192058031) (lf 1144021517937393688)) (node (node (lf 57727649128457) (lf 9445399575458545303564) (lf 57727649128457) (lf 57727649128457)) (lf 8120885333) (lf 991351) (lf 1080971125838446656))) (node (node (node (lf 10000375941) (lf 1080959575597105180) (lf 10000375941) (lf 10000375941)) (node (lf 4362543157) (lf 129752305074196) (lf 4362543157) (lf 4362543157)) (lf 141302345490653) (lf 70926889525345)) (node (node (lf 14429642899) (lf 9298023803242437673012) (lf 14429642899) (lf 14429642899)) (node (lf 17114325179) (lf 122056797306916) (lf 17114325179) (lf 17114325179)) (lf 132506789388457) (lf 3293521)) (node (node (lf 8191210140627843072142) (lf 16577511494) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15906480269) (lf 15838576720) (lf 15906480269) (lf 15906480269)) (lf 62129722499121) (lf 1008893184392585246)) (node (node (lf 7315267627) (lf 9395585036) (lf 7315267627) (lf 7315267627)) (lf 8120967193) (lf 8523849851) (lf 1117009268907638868))) (node (node (node (lf 106507) (lf 1117019159478976540) (lf 106507) (lf 106507)) (node (lf 16711622809) (lf 8781496940485470027802) (lf 16711622809) (lf 16711622809)) (lf 13134604257418583777316) (lf 141304358904001)) (node (node (lf 85232590831888008332066826) (lf 9372062987713613070400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194305118368) (lf 15570108458) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846266603) (lf 3309935)) (node (node (lf 15235080355) (lf 693629114774667272) (lf 15235080355) (lf 15235080355)) (node (lf 16040714383) (lf 140753461313646) (lf 16040714383) (lf 16040714383)) (lf 111830139851395718072385586) (lf 1135014319756378152)) (node (node (lf 26941189349391) (lf 127552744914956) (lf 26941189349391) (lf 26941189349391)) (lf 1810525) (lf 114852675792889672658419772) (lf 1135030260728823904))) (node (node (node (lf 9597722761) (lf 9371810772940340330536) (lf 9597722761) (lf 9597722761)) (node (lf 4094124085) (lf 87966299324448) (lf 4094124085) (lf 4094124085)) (lf 9076870068535266394310) (lf 3178765)) (node (node (lf 51131384569883) (lf 9298276029010826690656) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486466157489704943750) (lf 14898937904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1135037413930598604) (lf 3408255)) (node (node (lf 8412526037914533249156) (lf 120955406614536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 120960574963860) (lf 8121131109) (lf 1008905281906409524)) (node (node (lf 4362477609) (lf 9529802766) (lf 4362477609) (lf 4362477609)) (lf 105784551419033653416149022) (lf 9445872513900345000124) (lf 1135039060579942512)))) (node (node (node (node (lf 1204363) (lf 9150548914451132366872) (lf 1204363) (lf 1204363)) (node (lf 1564857) (lf 8117288049742616723476) (lf 1564857) (lf 1564857)) (lf 6510338081) (lf 70927023841393)) (node (node (lf 954862087250813074) (lf 8265006131814288850990) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138551351550132) (lf 11006197796) (lf 138551351550132) (lf 138551351550132)) (lf 7047258153) (lf 3522869)) (node (node (lf 105014166282395) (lf 12013797408) (lf 105014166282395) (lf 105014166282395)) (node (lf 1695939) (lf 8781641074365243818044) (lf 1695939) (lf 1695939)) (lf 9372026984762366017742) (lf 105562444922908)) (node (node (lf 128104447402149) (lf 7305604284502109274124) (lf 128104447402149) (lf 128104447402149)) (lf 6510272537) (lf 2023655) (lf 1135014321366990912))) (node (node (node (lf 4764852231) (lf 864790088797028380) (lf 4764852231) (lf 4764852231)) (node (lf 4362543129) (lf 999880487445594132) (lf 4362543129) (lf 4362543129)) (lf 140752589668572) (lf 70926621089857)) (node (node (lf 7895918115861830975622) (lf 8855446063959214129210) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 140748495257636) (lf 1581121) (lf 1581121)) (lf 9150666052579048063144) (lf 3162463)) (node (node (lf 10625756967207516225564) (lf 16577691740) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436465167) (lf 127558113624156) (lf 5436465167) (lf 5436465167)) (lf 70926083956785) (lf 878300894658461736)) (node (node (lf 4093992973) (lf 1152998479011069964) (lf 4093992973) (lf 4093992973)) (lf 6241869851) (lf 17114833147) (lf 1026938375871692886))) (node (node (node (lf 1155211) (lf 1135043453861691420) (lf 1155211) (lf 1155211)) (node (lf 94905178124558541550665754) (lf 127553684439066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 130307766132901) (lf 141304224686305)) (node (node (lf 981886983952621706) (lf 8855446078252865290324) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1153027620096901280) (lf 990900775847247914) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 7584194661) (lf 3375481)) (node (node (lf 6778331173) (lf 6936714436824497684488) (lf 6778331173) (lf 6778331173)) (node (lf 14698586323) (lf 8781650087062056714310) (lf 14698586323) (lf 14698586323)) (lf 2007251) (lf 878307492130979886)) (node (node (lf 131403384938639) (lf 891789697402585100) (lf 131403384938639) (lf 131403384938639)) (lf 12839366271999406669852) (lf 141304224768189) (lf 1035953271707844708))) (node (node (node (lf 9530605704) (lf 9150539916047970631720) (lf 9530605704) (lf 9530605704)) (node (lf 4362575925) (lf 8191201133424225517600) (lf 4362575925) (lf 4362575925)) (lf 1908841) (lf 3162383)) (node (node (lf 33537319477261) (lf 9150621013826612281444) (lf 33537319477261) (lf 33537319477261)) (node (lf 860231) (lf 17180917808) (lf 860231) (lf 860231)) (lf 62129856929839) (lf 878294296514854936)) (node (node (lf 3154452519) (lf 990866690986868744) (lf 3154452519) (lf 3154452519)) (lf 134155184283796) (lf 7852564533) (lf 1116999922052169780)) (node (node (lf 434227) (lf 78070694674446) (lf 434227) (lf 434227)) (lf 140202833862871) (lf 115457138711704186634747966) (lf 1135043458626453624))))))
set_option maxRecDepth 524288 in
private def p18007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b742ab43138d5a0c4a355c6ab06250d161a2805916f92f262cd8be08f3b0aa43ce46a78b3e1a9a5e1c59f17911fd61b287f483d316740f44bb384aa2f0a32bc65717652e660318b9890ff166c43f4b918b362e42443c59b110d037e03180de81b7018c06d40e180c60382071c06301c50bde17282f685df0b94177407580c201d2308c59d0c2109be102826e84db081413646198b3a1862309c59d0c25037603180dc86d30b9c1b4406980be01a22d8c59b0b6116b62cd85ac8b57166c2d546178b3a185a048c20901210866101821888f7167c23d4b738b3e2dca23ec59f08f911de2cf847696df15fc5b74b718b3e2dc223cc59f08f10bd617282f485e30b94178444d85d211320acc20702b10e2e2d0838a871b16841c643918b420e42361c6d50d85301e1a7833096b30f1c5ac4c05862a0c841f246d78d8a1b5a5b3c5fb0a1d1ff601d8174808b010c022823482f700cc3fe4173834a08d2009c17b002605ca5acc3c50ae50d065ac834106862d9a0d4c1a904691a36375868c9807169c3394be7806a069c0bd49b5839e26d233cc6eb0cf1299e1738330936b06dc4da49e7858e2c6a4d2c06317cd227644e89e701ee269244ec0f30216299a44dc5c90c29222644d88890c4e2272600c60903c2148a135c20504d526f60d981cb13792ffe01b808901452ff64ab825b12d51b2600d81708d231b2434846898dd61a225e9c5a117a5025e062809684d3081413446958d4a1a525f7c06117dd04fe160813e97c70f0c5f14b5b859e08d42d4867296b32d7c5ad834716b12d7e19e833b16bd2fee307840e97f3181c2914bf78b8a09a25fac2e90ae50b5e12782d697e7093416c4bf181960272349c6d50d251aee37586ba871f16841c74bef80ea01040424beb8786181c5f54bed87862fae21b840e97d3018c0448b9897cf02241e780dc97cb068c02a45e988662a1a2efc5df0bd215ca16ac04705e50b3e16782d504692f6e18b831d17530824103802a973b109c2198a9896ef11bc179442988522ddc20d842716d52dde2148b6508262da2214c41d086210a45b04805803e004419b806883030b945bb823505e60bd40c08325069a00ac1b2838c8ffb06a40668054824f015c01680f900cd048e091812704691fd605b838c8f43167415b8ba88c2b167430a479d8b6e166430f85050bfd16e62dc87f50f3a18743d047f58c5218d440247998fea1e643fe86390fe104d65ed8135173a1f4a5f1c43907d11abe35783128cfb19f435286b88b5f166c2d745b38b3616ca5dec1e30316147a379cbbd0de52e062cd8b8097572eac1064be184ae2e0212fc2b10cae0b72100c20104bd2f7e02f80808deb1bd43794bdd80be01840404bdb826a1e625ecc59b04aa16b25ebc3c1022e035a5eac22f05b92f4e05d835d071d2f460b58054979f1afc37486b08d3b1b8c34e4bcd8572078a5e5c0f514292f2625886a7830a11ea164c6a705912f1e22c8572978b28b41064ba78b3609545d34bc38b3612e42d64bb58b362e9a400c7f1100218ac3e94ba38ad217da3e6c2bb0a411e565d187cd0fe219043ca4ba397462ed431e878c976b18fc32087cc9767093415882d88a272ecc28947f9976a18f431387f89773163410d4bb397662ee25ddc10913451a7e15b8bba8ceb19d434f420d83fe08325e0c59d0b7e18425dfc203052609142c68218977b1bd436f47f58fea18d431887948feb1fd431f879c9777018c10285cb04dd2ee63d086410fb52ede2c485f6976b1f3431287da9767189c314878c8d2f1a5c36d86e4945b1a6c3704135826a1f5c31a878c826b18cc320879c826704cc1178134933303c44cc4a13942603d45164bb18b1a17da5d7c0ed13cd2eb62cd8587049616b25d5c6a70d371bbc34d4ba98b9618525d3c5810b591b6636d86d894230404508456b8ad608d25d2c59104352e8e3cc86430fa52e8605f8234943f03d40738a1e973f08142ce85cb0ae5085e10182168437080c10d45b98ffa2004311879883a7074c561425d8b72080412e4b9d8c761ff20f4c5bf0c25079e0f3822d03d106360a9818c97370d741bd4b99879203725cbc2050b8a09b2408c5a101660d741c6480d90262044140880c84cf0814133487b8b362e5a43bc59b10f50b7e2cf8187089611e216dc2df043e0b6a43ac87710e2189c43a4b9784aa16142d84b95919a23d431f88f8920b233c4828623120d2e4e11682d8910f09442d942f385ca0bca441c59b04aa16ca289c8010fa618bc3cc41af835e08bc30b437f8b42144c1988363080a17241c6822f0c290dde1bb855f06fd206e2ad856906e906be2ce838d0ad218420d6c1ad044206ba40bc8171036207c1c98822910302641bd487f84ae16ca43dc2570b6121e643c8883110e0e4c43f487990f222041cb887a90f30e741d48878902f205440e8397102d20561ce83a910292e462c185aa971f19ec35ec6d50d792e3626983309717032c04d4b89879615ca5c3c5f10ae52e160ed806e97070f3c1984b818b0216ba037c05900dd2dfe12782dc96fb00fc0374b79857a16fc5bc467f8dd219fa5bdc0c904691a2e374868a96f31674201864b0c292dde2cf8185046905b60b3816d00552dd62ce851d16e7062c23e4487890e240c24c8892890f1204243889496e3061423c4b6f846e07fc0b1827f04150b2e11b82730595) (ReplayFast.packedGroup 6 0x2d3209ec253035504b62ee8572818301241a8807700f6276454680c1027a04b44498b370866149c5a9833d06b619f45f2413d818208bc11981e5018201241a88892825b03044a2894715b2077c06081d5166e01ec546843300920d442938b53067a13441ad82f30d6e11a44da40c1966e01ec546843300ee276402483510a4e25144a3807501821a4c6178235025a04c45308b4701ce0cec09e835a985f01241a882f308e211d42a5469380920d4405d82f0827b1acc33c868d00ae000c61740c180920d4403a810d166e01ec6458077151a10cc4ec8be50cf61a4c060813d00aa00cc51b413d951a276407c80c50279030606080cd146e10cc07c813c97cb32740938abb146e00d45f24c8b966e01241a882f30962327a0acc1590055142e02486b719161b5c188850a99570be45954ca9865200aa653c08911020f445cc8ca5983a0dd404e4ca389a22b62650c44908ed01b6363868500d9327e1828b4c993b06ec56c4c9b93b232660da8ad8992f1a0433c802c992b023408e80dc827f040c09f4c93842605c2648c2d3053d323e230845b0ae5323662c802c99170d4435b86b10dae1ab41fc83f5021a0e0403a82f703aa11a42884c8988d217e42884c87882a321619d835a99070b4c2a74c81867a0cec5a44c4f8632313a63fc357009211cc1794c7d867a14a41ad4c7b89a60ccc628889b066131e622f833717ed31de0ba801302aa08542b940d7877e03ac06b4c2b88be13c21bcc58b06f123162f684f08cef012c61545ff8bfe19da460c8c1075a0e9c46448c191820ecc4624c7581e617fa639cc4506b531c613480e098df0c1c59b4c0785ca301a636c04906a20bc2635c0b3071d0036006801a98d300ec0508c67804a05da632c403057a185a620c33500d1300e1c78c41071927061c68596850b0a14144827b116126ce237852103c601241c682f68383074c4e081c11365179e2f38c0298c70c1c1808b2283a7070c0e9421b8132086a058c301165102b605880ad0055224e28b82f28607224c18189748d1717bc1f345ff8d1619fc1a485fe987b151462a48eb88b22d6240fc0b70055086e2c9821a903b30f4475881d0766207a475c3b9076a23aa61ec39b07420e8c41148dd867e01c2181c3031645224e17d830912e509e6420884504f2214242ac57918791bc633a86f0894b124442a448b89161284252889291b7167c2ce851e902f00ec04d4597902e165c46d839f0732238246dc8dd075623aa2cbc3b10b2e0e9446d449798c631942528497111d31966318895093e2402631c4a1094e126c4464c61808a015262fc4cb067a1aaa62ec53706b50fee086838107f52e3e083802d171e0f7a62dc04705e113361de833b06250fb602e84cc87cf0f9c18c83ec8b8319e433f85c100ad104e1b7841298b319f41ad45c1800201b2016c02d020e015a27cc17102ea12d45d644f189e20c6c27c41438b82170c1984137828601cc09b46cb808e1b2a135c2ab04d5315e32482bb0a3607a262ac4d309e9314e2df861498a30f0c1a983308c330af430c4c3b98762202627c32b09e5313619583e4989700dc0344c498202015a05cc353017104860908880982f13e427985c1182d311e2f5843d07d20cac2774c458d0a1ae25f5c3bf062504a60948bea97cb03345f24c4388e208d2620c34d05e5006600c8054899b13341894c3f83b601c25c2c34b170930f611d82ca856f172c15b861298770ad40704c39830e112c0ac4c3781a601520d4c1a1035130d61a386aa9867092410c41df83be078411a4c3186e23062097c12f026208d21b4c38506d11a8e0b4802a8aaf1a8c2ab4c2f82260f0406b401b803605da04bc36f012d30b61c3836898430b946104c2b809a08d2614c349022a01b2613c3330be20dcc1f54b8389a6018c5c14c25866e308e01c80689843134c6034c118b0e304260fc349022e01c260ec09b0b26027260dc43d07d1306626b8c1789aa15ca5c3c33306620fa426b8b86982b2d642b984d70661304e18986c08dfb134c1a785430df9304612585ae8ffb00940ba40a58ffa086204fc0a50022027a607c3d10ae5299e2f885e116b2299c2b94c0d8bca15ca605c333181317ac2774c01856e172c30c4bc788ba2f1a5fdc44908f12dde1a58b7697ef134c2a184f297d70d5420740d9877e03625bdc0cf16f502fe1c480be88270ef42094be18b4623825ebc58b0bed02e6303840a816b02d405c802a86fb163c1be441388260f7a5c1c35317052df6023802a96ef00f45c24b5f82a600aa50fc6070cdd26d636b850c9103022406e4815808e01fa37ec46f0a411bee1a782f08ddf0d4402480748ddb022404e46eb8b960adc134434583b60d122ffc1170bfe1ba6003806c8dc7132c0ed850e8dbb0124365451988d20bca1bfc51906fd07360e689b48db70d5c600460186a62fea2ffc05b17ad16960768a1e8b33164c44041af8b3a06ba2cbc3b710290b2e2cb85a485471664300420b8b3217fa06cc05b01b1035e02d80d680e3016403841ff83fe082a036c05900d9019e15182ca80af015c0334341840a2fda19cc34106722d7a365c34f16ed1aa61a98bea8d471aa435146998d521a62352c6e30d951a16352868486271bac18946cd8db61b3236ac6ef0dd91b1636286fc8da31b5437d46ab8dd21aaa35fc6e90da11ab637486be8aaf)) (q (ReplayFast.packedGroup 6 0xc466380390186358c49280310ade1584103820302f205c40d38462818706c449840398106017c1038209007224446b2802a807300dc49880390456087406882290356247c490890d1232064465b80c3127a202467f80e5123500e602f803912222ea46b2808292230b944884d658092244265bc0fd196d358e02f8d628b831acc2e086b09ac700c45be4d618d6231f26afc2f91269249617c89249a0317d46804d2f86663082488c91105fa24d25d5c3071219244617c891096fb081c10482e516f9019e1398bab00cd33fe1e48cfe82b301241a882e500c234bc17987f508e205626aec45d1829356e63189729ab30c1c6ac42658112099407045df8bbe2da6339866f0b52182c11a4b6596ca10645b44d59860a25ea475c30b16691b4622e88ea81cf039c52e46b58da21ad2619c2491865355e4b082fd1565355617c89749aa710d4298835a8cf70be459c4413882619ea6a8c4d1136d353e17c8b329a9b0bfc59a4d4b85f22ca2661c2f9139d1af635e81d1037e2a7a35ecaad03762b2a209c6bd08252e8e1748317065213d466184f294a703b45294b6b8abe2e8a509ca1301e6042c50c4b61885a2daa2b5c42f16c1158e2b1856a94ff29fc58846e986e2022c04e40d7821e1ba406b4b21964214c458d4d4991c218c446f4d478b0217da53fcb1b086a108453f4d4586560faa6a1c089013535061e584109a7f176c2b94d3d8bea0ccc27b45658aca0dd269dc2b10a4534e6101820702e134de09786ee94cb042c0798a6485931a6c1644bb985362ee414a4d35808e0bd2699c67707120bda698c59b0b3a19c2071cc0f01c534be02482f09a17084c685429185560a441a04d2d85d205540154d29867a34a2552c1c7036a2a92695c08b06e9147628d851d097d34a6265850c986730cc10c858d07cd349e15682d89a4b163c1ba4d238426324c0a0c025102d031606281409a430ac430b4d1f88ea0bda68ec155089930d602e8c34982718342e743c180b60f02108c0cd04210f061e08c1302250236046802a9a37080c10381769a3310b45844d178006035a68ac033018e021c04e4d138346067411a4d1186e615ca435c1f703de21aa687c0af046908461088816988705ec62182f299c313446704d0d804a05c2098c13114d7078437743f786a229aa1efc3bf01d60f7a0b9c19f02e5050607d81408227044c1e083f69a17022440b4d098792037a670c1d90a19292619a8ce0942301840208035175116962d28a1101f2041c5244a118b4a284450c46a382de1a8a3fec0110ff9341e101820702f134161df80f507c12c7e18c832b09e929ae2cf85a100920bda52bca5701e6042c5354a5794ae03d458f4a9d882a10ac54e4d038b3e0bda60ac3331829338e18a8ce2986b0ef42688c349a03080c102829c99ff082410280e096d7108c21a8b6a99fb022401d82130145303e1e98c0e990b108c6424cfb863233e619584f699ef1acc6434c5998b2015a67ac015005205c2679c20f002533c618a832309ed085e2c8821699df01241a882f299db168405d823499d7156c2b3846499d317b46294ce7866617d45f146bf8d7e1ac25b3c34716cd330e2c484648a0f084c009430f861e141a652c0b7194915fe5e0857e997b15ec6614c478666311a371c52b0dc528b611d8a2c99472e4465146c788761b1a0e9c631197902c618580b0826f073c0e940bf857204da025c04b017d0a8e15282a28d1710f43454ce5866a308a65ac2931969086e124821a8feb16843fa4bb38b062eca671c32309e932261998c88814b02940094ce18792301a66fc3c907d1337615681ea99af17d466b4bcf8a0a0fe2283c3bd082a13fc2838c87179e0fe2652c0b3070e329266dc03301961bb23e6c7cd0a3d324e01d8c9299b310ac1ad4cd787920faa66ac261023e036a669c45f02e9095e12b85ae99a3325411a4ccf81660bc2666c0b705ed332e1988bf585ce2fd2664c5850b5504861e78120996f030c404406d822a0d2420c83bd00d928b665b8a2d10a9331e19b8068998b022406d4b5f85ca01345af457f8c2e1e84158829a841b15fc1064c338b2602646194cc3850e138c2eb4cc18aee12745dec24305950c96197832500c22ef40f34cbf817604e265ec57509460b2a65dc57d041932e625d8882996f15e40ff4cb5848a32ce2c68216996319741288b80995f16042d54cad8576185a151c6230b6e0a8a651c021001e304444181768e6b045c39a4c9d988a307a400c5ef07d11fe63fc88009933161c12585b09917092c2c38216991317d427a4c6f85ca0b9c63548778b0a21da617c18b03d51b1e305812b081d01b603683f683bf1a1436340c1966e0304617830503bd30be59b80c118de25f461785508c8b106c1ad45d38586174c3224c2f8d9632aa4dac36f146d224e01a820f034605c2060cb3718de25f457d852716a6153419e8945008e030450581db136a2d0444986b30d6e1ac436b867f185e2d1c1a682f308d2328c2864c2f95f62e140048059194613324dec9bd1631224e2938892936b2bec637897d136a2a3403e8c9a97cb276464c8afa936b2bec637897d0182282c0ed8047067a149c219835b0d6e1ac436b867f00e2043408a8b47069a2fb464482f2928b32ac59b4893884e0d6a0c6c19f08e20632349c3cb081519f6216835a84a70ca429241df8a8e) (ReplayFast.packedGroup 6 0x2f3e0da8a70977b0cac6138c3085db017c01882ec88eb013423a82f2815b02b40694bbb8bc615ca5cec4d3088211141a9854517f12e363238c52927b09442d645af84a219942d745878562226a125c2b91a1d07fe2be828303fd02961258587014a322a40fc3cd081502f605e881e91130d7460148758b8e2f0427a46af867a14c466c43438022037202ec05d09a20d0c35746e791a224f446c469990ea222431186350c7623e20bfc57502fe187434c86e7177929ee30e8621114d25264a481d9125129e601c8938925f123c3f148e1922e075c497442f88622bfa1eec42b085e2a121edca7907b60f744704a7994f223ec31288f294f3187431888f4883329ec20c8a7896bf216442dcac50386270a42cc1b7039e26da24cc859109e1264426485990b6217c31b8858954705bc0b4859104061a8c5c68b5f112d216e31e885a912f173c5fa487d90fa0f7444b49ad862e13d42334999863632224cac2ad05b9262e0e381b51545194e0dd8aa681cf039c4e945a585621852075c2b10ca60b72072c5a501d6268c4ca80e5135926264ce89d301e2263a422c03510890c0e18180b091cf06dc56940eb81d626644c540eb81fa03ac4c443db91ee0f6c4734a1d943a28cc07c8a86943b04040838a1c971b0cbc6544b5f865a0c9c0154aed80623102422c19d108927ae0188cc68133092404c80d281cf039c543499793d603d4078899693d727ac0768a4494ef0c5c19484f684a733c45098cf9081d066618f825282ff090c0bf819891ff18cc3108860892323fc24844198832105453b4a6d909e212c24e882a94d30cdc2774a5388362e72523ca47162629440758a7c948f291c56981b315e9291e08180f7148d284e18a8319081d227644e8b148e5b2c6c58a842116211c8e391872c90c7189c43149e9909e214430e8852939b01341a78d1e90b718cc42d44998c621262391c72307521c9a4d3c9a7139a03dc4f4484582a605d227dc4fb108a284c0838a52908b13ec422490381e6042c534431b86363512480cd591669224669a82f1069e0b7a42bc59b0b3a19a2418c45f098d126642f863d10a1122e24c848b091e129c448482d96be11e2252c831094a20b4244882e894b128c252483190622164246885691ff123c253882c8933122c481849311291246418849310ad113e2278499092113ee27d88ff131203dc4ca48ff81de2eea27dc1051425126624e84950ea512463aa87f309321f8a243c491090e240427d88fe937b24ec182894284d30aac134452b8a562bf42948af28a5714dc2958b38839b07344de44138196104a47ec4d906611b0608a83bd067e10b434086b30d8201c45e7867c911f16ac5c8858109dd223608a88e491172c4458b82fb161d171e2e386108df3152422c46d9830607aa1abc06106ae2e322bcc31b1899116622c8c190bca1174278445989e613d422e84591a7d15b62b6856707a915762b6855d06e913ee246888e892313ec248888d09062242248c49d092223f227dc4a30912125444544b389661a9a1c8c4fb16e5019e120857900cd02c6058897a85db1fd401582ed017a0e422a0c5050417082c2a086d90df1096e58d8a6d04b62bb260dc22d043e06aa272c5e109ca17c46654be798be35825e9c337189517fe40480f50bfd2f161238cb29163080c123823484fb0a2c13e88b0921315e45e28854916709d4143827f1165241646889051212234a54ec04700a9065e0c88197157123462fc88d0923f18a448f48438666210a0e8c1c703a129260318a488dc710b454e434b86961b8a0aac45b02a915c6128857097730cdc33141d38486074a05fc0af017d253e01c894e93670d3c4d941818cee0602285c3470a152eae68d8c769753022461d821086930d2402c867f0d5600246144b8b8a5234a2590c0471885035e35980d70d612b0e17c8b10923311646ae415582aa11cc48c4a1f8f9a078a4e5c46f1842266e28f87cd11350c8e19184ee91cb0d2c61f481990320ee447245618a360aec30945598ab21584689498d93a60dbc4c7493d92122414485c9091215234649e89051212234249ec6250c5a187c46a490b8c72242a484c63f0c522422468c6250c3a2342484c6351211249631088c8923f187431388ca90bb087c16682b31771104e0198ca6805b00b4083841284cb0f4c13248438bd6306a420c35d05e1035e346867f01ad20fe21d8a1e8cc717b461e4407880e31b2225c535067a0d6a0c3c187089611ea2b8c663096a16b22b2c4b5172108461bb80890422018c2ac8561103600d402285650132031c11a8d1302a605dc015858f17e915961bb808910363074685837506be31c22acc5590ac915862b8856106e920f642e88590c4e2132142c285108220f413a883e908309fc13b884285130a244204643923e190c464862d11f107460e881bb1585190e315864311ad247e31f863d0c4a233248dc03b042605e2422c9cb131a03c44cd428984ee0a24422491989aa1132354cb1b0a722c8205cc3c301722f4c354401b806a006c02a4911806a05d41238d13008a0232486c3330bd630f2404c0f500ad02de1b280b7012116be2c285ae8adf0c044be42098066080c1048b8a807324c44948039036a244a01cc03900fa2eaa103c4d306663142068c40905e100e601c8913126206d449440c388be2f9a01cc9290072))) (q (q (ReplayFast.packedGroup 6 0x74157831f00ea093405581a7184a01fa055c1ab00fa1af2046c49f05d200a400a82e50156023417d8a790a86139c3a78175196a1cfc0b18aa712460a9c16c822d08fa066217dc2fb0eb202ac62187530c4a32c43aa42fb811a02ac00a859d05620b641538931125234e4075c1b112410236055849f1886089410e821f04a20a9c3aa82db011a1d4c31287591922131a046c543011a1d6431382fa8157127c621875701d6150c25a87550c3a18cc3ac874d0562184c30b8c650b6a172c1f783ff0e661d043a480ab0c3e093c1d286fe8c3f0ac412f82d9027609c406a871a896b127c62180eb06520c5c25a84f681d71d5c3a986310c3e18dc3aa87590e9a09440a780ea8fbf18d431d87d48a37146c2a747cb83662b5a3a8c14f05b915ee00e831f028a01d224fc2bf091b2cd41728d4a88d71db43b7861d0ed50bee0a7874c83331d4400e831f055a0ac4157873d0eb2066403a85090af50afe23f848d057e11ac17d84e70f96126c24f47cb85d200a400a82e50fd61f8c23b86a70a2e1d540ba876b02be07b4553479184422e4a24fc4e714f2310c17482e50fbe167c23b847b0a2a0a9c110822d0fce0b643148790892b127c25387e285f70afc172847f05d212342358495198211dc28b87cb0ed607b457882fb15e51f2e253849588d60afc246847f188612543f58c770fda1d4430e8633049a1fbc3e5814f04bd125617482e5092a11da386c2e905ca1f7c353874e892b0ba417286a70a2a1d543ab861d0eb111ae23f82e905ca11ac23d82210b65124e3ab86230eb111ae23f8bad0b360afc53c848d005200543bd846b09ce2e9c2c082a702ea1d4432e815d17661e4a235c47f091a310c3f6846b0fde188c443879288d712343f682bf08fe0ca418b846b0f2615c427b446b98860b9c172863b0f9621fc664870d0f5a0e643e083ff0715113e3f584950fbd0afe6218493188611fc235848d05d20b943f486a708f608a4110822d193a113c15f879705ba0b64153814f18bd1236621848d092714ec29c8af2891b310c249888f091a168c3f9446b86520c7c46d846a891b11fc64e8c4704a21e5c2468744911f124c23f8329062e223c24982bf090612043f942bf857e310c6548ba2988f095464e4ba388fe0b9c3f98c470fc614ec625893112662e8a654c5a3188524be2df8bf483ff08dc0ff4493892632a4242c485125d32a665c849319512ece13f8aac89272ecc23f8cbd0926310c2d1875499e32bc4665cacf036a273a5d9c4e708d20ca418f8bb319e2342c230816b1a1e346c17482e7173e195c14b8cca8caf0a7432b4d0f85ca343c5784d1b8a4a11fc62182e50606123c0d187ff1006188c310879b0faa053c4ca4d0f802a0b9456781b5198e273a685c2e51a162ac457881b1159d332e24782fb19962c4235ec6bd138e270c0e289ae9a170bec67ccaf3156606c45684cf188fe153a059c0b30ebd322e645875699971ffc143879a9983129c3f54cbd85d200a400a84f90b06119265bc49b0fd532a624284930e9d11ae17282e908ee24dc4a1894b08d614b43f44c9d86520c5c5da85ad0b0613ba648c329062e0ba4011831f14ce16fc5db4c7798ee1fb2645c7450c6a1d5263bc7eb0c6a1e4a638c75302c21df21eec3dd166210d45434c47988e1fdc3f986350f2d317e62f87d50fb218c43e84c5f98be1fdc31e87fe98bf18dc31987f298a3318c6aa8972989b312c3fd86290fe5312e625862d0c7e200a625c7a30c4a1e6a623cc470f3e18c43cd4c478c7e18e43ff4a5181ea29425d1cba30b7e323a621c2e517972f2c59749bf836626fa61fc24d132930f63068c8e97ab0ecc1cd87c497970be459d4b7f830a11f213ac27504ee1dca06bc42d01ad0ede3d487b7073b0b9c17283b7073a1c0c63587a491fb0d5403083cd11f929161118bd4948726844c980f113c50f2603183c91a5d290604f8d2b013528fe5d984f89433290420b8a3e934729142108a428dcb14e457f4107820e2f2c519465d8cba24f2370c3cb191d1b561e68c8e8d9b0c2c4ba464995fa15ee6188a0c8aab2c6c0e58afe893b0bc41b18c2088a70b7c5fd817685af057c271857b093a330437286e10d9a1b542298555197907a6156814b05ad02ce3b686350ed5023632481e88087018c021808c815f02cc05784108497093c156824b046a02cc20845718b0615c2322c33b0c89207633b82f68d83221c40e4119943203b44d140d581aa046227fc0c109fb2b440de8ab287f3015404241df82962dfa0c5c51f0316148a0c3c18708f60ba40154071877a0cfc02c842d0d82133427f84fd00e2077c1fc40d7867e035c1ad4c3b89a6150c28f4553838e115e0d889b688ab11542a984569863075c0ed8ada985332746434c278fea165a5dec5ed042632424ccc5f519122ef44cc490986c60bc247dc8f111e618d44634801887a2002466c8430a92233247cc14d00a920fe169883e919b1b4462340ed81da23340da8a4c919b03b452746ab8cfe132c355800917091a8667d83e885df16842cf82ee820f03b40838a5c8d2323e447d8635119908ee11d8908854f178c2f98bf48403163410c4119854e080408c86910d4114462fd8b670a220c4423483f5070234d22fcc3f903aa17e4291440586c610141ea4bf986ca0bda045c08b17f1300e1c282f697f300ec10983710145) (ReplayFast.packedGroup 6 0x162c173837482bf288c0db8a2682bb1f0c1ca87b482370b145774069833e01a4083cb5f17c902ce0a783e8814b0ab469d409582960152046c7e109c61fda042c07d060501d6083898880d3310c15f8085031e02cc0348075055a077c59a8199011a005400e8cc707f102364a08943054e0c9c18b8015004e05140a78cc707d203744eb8b3f14be10ac07a872880eb02cc04a82db057e01a44a08943054e2a2c046811b010a063c621832905d200a400a801d063e0b9459a8435014a01d415782dd0442091423d852502e206ac53b8ceb08061692052c015198e020204ac2bf00d202cc08d8085031e005400e857b029601544bd807f184a065a046c069011a046c62182bf169e14cc56b81d90a9e1da2046c2bf00d225044a180b306520c5c15681e50f220a9c2a784f480d3057c05280b3010a063c621831705d20054173801d011a0aac53b806908ba2e7c0ae814f05ba093c1fc408d811a057c04a829c835707b43b1415d82ba06ac3ee861d0fb106ae3138633100d05763ff88030c421f5204ac15f014a05742a18a790166046c042818f18860c5c00a824503d629dc034809505ba06ac03d8553043906ae0f380ab0eda1dac319814f0ec502360af80a502ba150c0598c4305b6023412282d91a4e0ac42bd80ab08d50236059815f14f206ac046809586520c9c173823105620aac2e78bc6811b02140c7808d0166046c00a801d05b2093c02a8095038a08761728d57156106ae042818f02ba150c17482e501661e4423e80a50985057e052815d0a8629e40598085031e0ba417284e703d632d40af8923054e1e4423e84c2814b057453c80b3023602140c780290b3615c40d582a703d602940af8255155906ae0ae80b30ae229da0aec15d06520c5c27a415d810a063c18b801503d60574112821d054e01a435e415d816632d408d808503f21df40f6815d0ed2248449182a71a4d02ce0cc811b016602140c782bf188607b40fc875f0f2e29e40d58943054e29dc3cf8cbd0f36187428d87a2835707e43cb81ed0ebe150c0c781eb03ce06ac0c88553036201dc4b441ab85ca2ac454f8ab3036a26bc17e807712c1066608d8085031e06640f581ab038a09560d98a9e83d700a400a8cd28333046c15f81838f962c5a0afc15d02be1de20b1c2f915e102ce059811b85ca03ae57882f915e502ce0fb8084814f0e5c3de40a18242293a04acaef12e20644556408d8052005422f8176810b03ac04285810b36058c194831705d200541738023063e009c5c08c111792087412a86ff054e299c39f80b306ea1d043a380a104e60254515408581d6021424f82e905ca02340538c5716ea12f2053cc4309b60afc24f8163011a066407582e9010a0b942a18b7305261fac53c811b054e095c17587c50fc60b9c053868f0d4a1a7422a8b6f071e056c3bf82231965046e17285a1126e0bac3e240a79886136c15f849f02c602340cc80eb05d20214172854316e60a4c401862f0faa1d5415281830fd629e4193831705ce008c18f84e5054e111421f825702760fbc17587c5071e1004053822f0e7207ac035811a85270b9c31487e70fde15dc22384510d9e19d45b783b90f061c5c1d685990f750666194831709e502360b180eb011a310c2738c4d01d6127c173859d0b7e29e45e34163811a127c3a281630f360b9c17283b90e0231ac13a40eb893e03ac0cc427587421e2a12bc2e515e20b0c5874199810a023424f8c430e8a1d5c64584930c7218ec3a9874d0a861584656855b07fe095c3a483a30dfd0216046849f1886007418f80850e8a1cf413a8757092618e431d87530e9a150c632819884eb310c24f808d010a1d1413a859b0e7a160414987530c5a07d43ac8931125d0a4e621849f011a02143a282750b3600a400a8a7909ce13e415380a5035609fc39f42758e7a1d1400e831f19161d5432086290c7e1d343ac875316f2150c0ccc075015502ce2cd8329062e0ba4011831f0b8a299c6a34085811a127c621808503321d7c13a8205016509d6621827505261dba13ac62d0c521da425d876a83330214046849f18860ca418f8199052609d42cd84bb054e148c4a4893084eb0ba41728c4b04ea1e5c3d18a790a862f0c15387930a12252a149c59d14f20a9a13aca79054e07bc4994199811a127c621801d063e066410280ab00ea09d414987ff0c8218a43ec8c65100d0a4e62187df0c6a188c632880284eb310c3cf879b0c3a18cc3d18c650f1d021624f808501d508161948317097612e427740ab8c9202ac61881dd158902ae4fb81d913f90216621849f011a021435e82e9003a0c7c1728275040a1bac1a085c504620ad460d8bf500ea01f42c08c4b035602ac3cb875f0f46150c5e186490a121e4a13ac085011a2f140d582750f0a09fc3b841ab95de2b2c0d88aac833f0c5c00a8068810b127c18b801500d20212091c0ab15de0b1c53e40ab85860b1453a4085834a067c0d38a7900fe007418f82e500ea02140918937121e0bf449d408d893e023405580ea83330ca418b831f0a86148425684ee81d70ca418b84f5096e29da055c08d049a127c014801501560b641498cc701d629e427382a702f224cc49181c7122903ae194831709e6117c0cc82a7126203ac49441999266248c0d8892c82c70ca418b84bb097213ca055c22704620a9c11682db055a)) (q (ReplayFast.packedGroup 6 0x2bc44e785490173073c06040b181562e2a053c029166a008c034854901822bcc121807d039e2742014c2e515060be4542402380520b9c1728023011a31ac05383ff0f6d029e1d68450811b02341d683950f8902363db83a10f49008e011802900d20ca418b82e50cca194432d808d02ba029c3dc87890f761e9415285b7016208840c384ab0e8e11fc27787ab03fa0eac59582f900d2186c17482e50552082c1c8876081631eec194831f05ca147c0f287ac814f0e543e38329062e019c24680a7095613bc3df84dd0279029e3e48329063e147c3e085010175023603480230cb619440148329002a0b9c00e831f05ca31ac121806700aa123411082e3040a147c09e852b02c20ebc3da4023805201a401180a7011a191c1cc40238052029c033848d00d2169c011406785ca0c1417d40238b3600a4033806905ce0b945fa80230c0a0e2c046c08d074e0e6c3d2408d8f7a0e543d44023863e019c2cd8069065219bc12885b1016204f401180bb011a147a058c069062e0b9c22c402380d219bc12885b10172090c029859b027a008c046c4ab0119008e17484c10162119c01181e881770b9433d8b2c81730e6401482fe81630b1c3b482c703a61dba038c11500e100a617280670052026e49b82f91275019e1728d5f127100a601482e701720dec049824301620f5c034861b002a00745fa85b50bba02ec04d80670e561fdc3e180c700aa1d4c2cc877d0afa063a063c2e300a608743f9409b80d202c405c8bf50bba0c9c18b83e880cf02c405c8bf500d2177401482e706f6090c1748015004e019c1718053013605ac23284ad0801019e01480b101722fd405d80690bba16d4173837b0126090c02783d70652005400e831f00aa03342cc80c7046e019c0d58659046a05f40c5845500d2186c1cb819b04621d54397818f84720a340c7423180d2186c223885504761b7c138828d0dea07a438e879d0e61066e17482e50efe1cfc118844703362dcc0f9875a80cf01a417482e70cd62e7c03381850efe0e843ba406780d2186c3ff84630f021e7c0338786846f01a4194831f05ca16bc32888770956147c11881850f8e201c0f287ec830b15f40c2423185ca1dec3ba878303cb0bac2808b2c830b01a430d8185031e0a0c0f2418f8bb21bc465d4185846e08e43a240298172090c0588069030a00a417c893912762fd405d87c307360e0c3e88437166500a6014801505ce0b9449b893517ea02ec3e183a30e22014c2cc817708d62ac20c2c0b100d20ca4605813d05ca0614591853715e106160588a7900d20ca4605813d01720be449d8bf50bba023205dc06905ce0c7c172838b071e02ec3028bec8173090c058806906520b9c172858b0b1e161460582fd091a0e9426380b900a60e2c09e839d02c308c438a413d85ca2512058c329062e0b9c172818f089e0dd41bb83f909de16140b080b10ade2caa058c0b1027a056c00a82e7004e0b9460e8c6b08aa0e7c592830112ed04f600a8027035a12f40c2813d183902c61728497098e02c20b0c2e706ea161418b8329031e113c27783f90052005400e82e5058a01540bb8497098e31ac55c8b4d02c21f8c1d087be858b0b9c1ba8377002a009c0298c1c8483090416586f3054500fe01f806c84631c4426e870a814f0b9c17280a7076e0b143ea839318d61f12112c22504620b6223ac7730e7e07c43ad446b98e21f82231c7f70f3e07f43ab41ff8afa07fc37885d683cb1e7c3b9828d0e41008e011801d004e079467a42fd85d20b9423f8495090a0bf438686a709361d5222ec327063e0e6420543a5898e0e9425e41a98352131a22ac1990ffd0e7e2ea839e888f0ba4172847f094e123c25084470ea504f6029813c88a30ebc389444f85ce3492223c6a70fd109d613a879a88031644194831705d213d44d6846302d613121ffc3b90e050b260f782c916dd0ea639782810efd029e16283b718de0ea4053418785d20b940c38476858f0ffc16387fa87ff141428487e887f30b9c2c9837487571ee426e87b482c30eac0b0877d09ba1e021d5c75709ba1d4a0c3c329002a008c00e831f004e0b940c581870a3d0e7e034861b05d20b941d584dd0fc61de4516847f0d4e0e7a1d5c2e905ca1df43f98a2d08fe1a9c1cf87e909061f821cfc44f090212243f142e389720b8a0ecc39f03b607644fc439f873e27fa1d2c2e905ca2dfa1cfc1dd15910e761dc83a30f890b161db82c507620eac3ea42c58e120b1438942ff873a1c1417f8702873b0e7417f839f0f510e763de83ab0f490e6619382e7063e0b941c5838f0176103a1cbc57d0aea1dfa17fc39907261c2217ec485196e1c3217dc2ff16450b8e194831705d2160c27a8462811b023427084df0fc9090e1728c508337090c0cd42c78a061fba0e9c5010ec9066e0cd869703a50aa6154854084e708ac13941ab856206aa162c3a907390176171805c857f0cdc27b427d808e224212bc28704f906363168256806f00dc376404d809a0632156c5810cb90a9e1a784748407080c48842939a622da2139c2231a65095e293890a812f03f404b40b9886e02e212ac33d1aa5088617482e5096508761d2871083d70e843e441e5851e2a8a0d5c329064e08c41558896833f0b9c2cc419987421f1a077c19901da271c077899c833328ac50a80f3131d057e0af8a36831f) (ReplayFast.packedGroup 6 0x163c5ff813c80e701cc1c7805f066e30841a784d311b600e401b8c0f08920cdc02f8c21079e0d3c26983d1060208cc1c689cc80e70e5c1c7805f066e30841e9834f09a6236c01c83d1006e2f1c0d6806f00f203ec2c485910b1e2ffc0cb80cd00e6040c29e887c82072bbc0818a7481f70e3c02f833718420d3c26988db007231fc6074073950e2c4c07d8a32806f0e3c01c806f069e134c46d805f066e30841e78a6900e6055c60785e50b1600dc4e5813d8612033658b8b3f021228d2039c4d3071e29a402f833718420f3c1a78039072e01e403985e50b16163401b81e108860b6c0d680cd032a0e6c439888510de0a0453f40cd85b60d040c8820b16da04f40668b1c8417082c3718a8110da0a04438434196162bbc0848a2880df0d3c26988db071e017c19b8c2107a60f3c01c84f3163e16242e88c0f18fe01ba0cbc197032a2be2176cb6107ba2a420abc34f08e611340ab830083c31bf423781e1113630ea09ec39b05da2c2a039c34f11b60f4c2fb8c0f0db611cc22683410a42009403980da80df134c46d803907a2303c5e384490a4207541d5833f007a01bc34086bb06122d1409e8b3e87570c24504438f871e0e5c1d5807e87eb303c61043ab8dba0eac1cb8975075623aa1f0c30712c5066e269854311b60ccc0c3819b0da208321d5c397060e0eac4b043c186122ae21d5c30707560e5c0e3896c876f0e5c6ac43b388120bda1d6c38107e90eae183839712a10ea619f867f0d5a17e446e43a1872e0cc41838972872f0e8403b8396874f0c1457c431780660c5a1d2c30516890c5e61c831687470cc459143a193d6020403e839685ff0bfc5884397872e27441cfcab3038e2bca1cec9cd04690e5e1cb838f0d960c1455c81c715f10e6e29e86e487330c145044397871e0e563658393860a275a0e8c1d11552072c557438f8662273c1c78ab087230cc459183051651088e111838c871f06ec0e38ac687170c1455c40b5816a08d21c1c045011e00aa1bfc2d3087d0dee2a285ed107d0dc601a80cb19b6329c08f821086cf304441840f781ee2682120cbd7048108e611c8bc717ed0d5e22f82eb004a246a1a1c12b0c010cc617c8af306620be419cc1b515a1081e11c820686630cc417c833918f233e219cc2f913a10cc617c8d4c8653071c0da8aa0863f33ac18f432783ee235449288d6863f15b41ea855f08c90c5e031808900550c363258c528603287c29041938602260c180896f03262592048c36701210c060cb8b05032a2aaa17fcad103662bca17ec2fb138508160ff82050dc10bee2a989ae85db14fc5b642eb8426205a0a0c91b0426032c0a042e9836a2b6a173c33319ad09960458cfd04ca3442172c5f504260a7414f82ab04dd0b8e26985450a3d0836199854504190b861b88bf085b30044633423d89ae08f2165c4d51a390b1e2a48c2a858b28845258121156d0b062a288c48553071c13442a596f62e82151c4cd19ed0a36055806e850706d454f4275885a040462c426d8a7e3362134c1bb1589051e6638147068509460d889f4849306c44b442438bd6215c46642419762027a11cc353047108f61e68186847707b444f40e38b3a022407186eb173e33f41af888084730f3426c8186846f30d456c4231836626da110c337168108765a1853515e908362698c08818b0b04062411b841a046c57f421780ee27da00cc0110031083616089e6841703f40818a2e840f0d4c46d8b89030d00de01b8bff049232ca02dc05b17d5010e29180731425005600a8042840b005447e40b5802a02d205ec015017902b600a80ac8407005417641ff802a0d5a0f5c015170507a600a820283cb005410341dd802a24620e9c0150d4506ae00a8a10833f005460a419b802a31ea0a1c0150285066600a8b86831f00541bf416d802a05b20c3c015066100ae00a802a830b181c220417d8dc62a6a0b0c2f9150505762e6826c827b0ef420a83e081f30d9c64740cd858621ca05fc5db181902ee0ee88dc815f0d8c1b28c211059029e646830d171d024e57a836f144d0236622888c80d3331444083d304d1019e123816b042d00fe5f7808080531e4466e4023850607fa00ec2d30ce50056033824305ca005400e8d4f164d00760118029002a0b94034848d0a8e0ce42a480c1003a2c8c5788b2d08463174358867f111a280c03b8cca804f06d4567401d804600a400a82e500d212342a383390a92030429382f915e62ce4265801d00ee281444681db0d061b5c28682eb007e2cc467284fe803b008c0348029002a12342a480c10a8e0be459c84cb15e60b9419c813b064e0b84173802713a20e0c05d841f07161f241e087bd0bfa296c32f86610cce11043e3808d073a0f5c382872501ba014c05f819f01f2061423a4015804601a42468549018200a400a801d05ca02ec0498055034e029c57881c91561029e17c84fc81330724559409380d2117421b86670cc20fbc09d832705ce0c7c1728c6b00a602bc13a82e505ce31ac03486610cbe029c40187ff0eaa0a8c11e86f70d36023404c83750b1e0ddc3bf83a90fc6024c10640a780d2186c0cc80a703d5031e35f8b8a8177008c03486550c9e0b9c17280bb0faa0ed45ea8c6b0e2502ee17382e507660e841dc87bd18d61c22053c575048100a601482f9014d00a6014824300fa01a401182e51652)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec29f8b3487ff0f8401b828b008e00d40d183fd849e0152185c8f1061623ca1fcc3b110410fd66a488e287c300dc1458035008e2f6c27684e906320c74230834f03c2060c1f085b107ea10fc220866b177a023c301860906ee00940a98c8f185a08d21fac03708c20f842d884e909da19cc21483d287c313b401b8183041e0a7a1eec8c703ee22121e9c2b907a32cec1828b508797232445a8871118e128c51643c189a6236c27883b78be62eea1d9c573070a0bc2103c1f715fd0426084860f0821005e1a7838507961034603840b002e081a102c3f704090eae1e586d4849b0934679416f975a220c00940b5841e05a40b780b4825313a418c834f09a6062c509852302522f321d1c0af05e101ce0398b65152d0e862128417152504d6674819a801f003c0108a3f02690b2621a86e308422a6211fc823114e23b446488b9047e0b220fcc15715fe0e5c41581f91099046608c8a4301da286451e4119872e10ac2108119175e268a1ceccd519a10e5e4cb89a901da286a16bc84b1056211c42782d710a10d9615a8a6a864f07ac34c8365064e07dc48f863311b10d961b2841708562c0a1b2cb0908422c02047c6030c12323c33b802b011e0d941ce438f8832108c68c4353860a2b5a07cc34f008e078401a8b7d005603e4610409183a6024461043418b7208e2192c34f008e078401a80550df6059c05e8d12863f00d452041858ce606143354309869e011c0f0806316fa0c22008c0111a190aae5888aef16361cb429f82ab11e20c2e30e88f48613018c1fa43018a2a0b520c7c047069e14540c782f6820b041458840cd854e0332051c42901450bfe17f883303da20a217fc1ef107218d441d42ed8856108459e41f5806e07d414542e3869e042453541f5808e00d402a41f385c607d40f9882885c720940fe8832857323ec15c88f70c7e232a15cc6390c6e18c446442ab96222bbc396853f11e50a2e6ac86cd12010a1e3d387d307621c1a140c8a914f622aa0bfc82b10a2213c4298a6d02fe20d213fcac5037e270a13bcb1104cf0c1458b425b8366072c4db4257869e0e141e582f70a2a104211ccaff163615544df40a383d6028a011c77700461f5a119c9e911fe218c42f420b879a304a103c34f0a2a0eca0f5c691123e23dc31188c883c3168468140a381462c6a0ebc0cb153906b60e589ba8337062c0f18522832f19cc3018c0c832b269c4818a5501ea2c720c1c2ff060a060c57c419382ca00ac18e84f281ef03dc588418d864a148a084c2bd0572148a082c10513c604244c941058216041451e40f794ca03dc4f14189981e03720c3c0bd05e105f61c482f082bb0e1c17841578c862e544788629118d050e58a8b1b084204f6426811b909e189442941039166095c45b8277117903ee46886e7120a063431888d68147028c45d827f1195028e1458287116900ee044803b1752028a066cced0cee1bea039cb6102f900de0398037074501ce1c7833700be134c1a78c2100e607941e280cd0a8611bc61d87cd027a066a066c38f00e6017c19b8c21078e134c52480cd17a617d469e80e981d209bc074821f05562e9414f40e9853a0a6c1228ba4819b00dc1cb838f00e6064c0d684d31492017c0f2833718422c440818957130225bc0668953022e25ac0ae8bfd10ca075c4348bcd057232fc4e640cd806e2c441cb8103071e01cc2698a4912ae064c0d6805f066e30840ae8bfd104e03a403c895880e70e3c08d805f066e308407d80cd009201ca07dc543069e134c23787cd00be0cdc61083cf07a203ec09ec22b045226ca08dc397006e25d4081c3970616240201bc397006e0cc44b9803718c501be4028b98806f0e3c02f803703ca00e419b84d3069e30841e283b70a86046c46d81dd041900de1cb8331006e0f841c7806f177200e419b805f184204f4081811a827b00dc1cb813d12c101be01b839706620f8401c838f066e050c0f5815700de01ca0abc037072e04f44af895d0366256a0a1c143072e00dc4b04143871e00e409e80fb80de03ec039406f80be0cdc610804900de033209ec0370781048e2f98572806f00e401b838f076e040e19b84d300be0d4c0c383cb0a86236c11c4037872e00dc124896c806f318c1c780371772017c19b8c210236040c18481b115ad046e1a784d30a8611bc4cd410386122be201bc3a1072e00dc08181c512d9040e57781b112cd01ce02f833718420d3c26986fd0a8601ca07dc05f066e30841e883d3069e134c2a1846f11b6266c5e38a690bca055c607406f80be0cdc61083d107a60fdc2a18bc7189d00de1cb80370a86356201bc03700de0e3c02f833718420d3c1cb84d31ab21bf4039c46f019a0624180406f871e017c19b8c2100e603ec0398545072e0e3c02f8337184200dc02480cd035a01ba07dccef0a2e101c3774073872e0e3c02f8337184200dc02480cd007203ec03c807281f7017c19b8c21009203341a784d3063e29a40a183d506c631b2066c34f08de30ec17b85c9080901ce098826700e6291c0d6819705b620bc41388290736048c12d4073871e017c19b8c21069e134c30382e308e6081c2f28a690b0619a41fe8c6c806f00dc2a18309162e071457c406f80f2110c16d819705da21c408d8123152100de1c78039069e134c46d805f066e30841e883d300de00dc5e380730b22) (ReplayFast.packedGroup 6 0xa2c1a7804703c2003c00b804b02820b04214802a809700d46838063009608540b28c0f03d2023e130811f01bd012e01a8d0702f20a7c14a80250be609840c4811d1a2500ae145800f03060b0403e802b0087010c57f402b8096005c01b800f0516023c0b28047006a0d3c26982d50df602dc01581930a2a144a047c0170516014c14580370306003c4228035069e011c0f0807b002e012c04781790042068c09d8d0704e2055416a86fb012217cc2f18573070e0d74057818109d60a8411f88c1077218fc410409189e214540f5408f869e078c15d81570a2e0b52025c0170306003c1608882808727740da8adc802f00dc14580350306003c6838017059a04a2011c37715f2024c5f04017806e0a2c0078183006a05d40108013042a0d3c02381e11a0e0554269801709ee30842f189090ae5005e01b800f03061ff4679828b006a341c422834f008e078418c839d006e0a2c00781830a0e0b04214843f00262eb403e8017004613ac0fc82bb092e2be41ee81f3072e14fc52181b515c9008e01b828b001e060c28382c100260d3c2788301085210fc5d6807d064e0e5c16b4017851600dc01a800f1a0e04a2007c28b0086003c00b8037069e011c0f084d3004608141d58bdf180d005e00780370516010c0c18663069e134c00b804b0346059c61f82dd05620abc2928a6b0102011c10182f0809700dc0078017051600d4025822f043e0abc535808f008e30da039c07305920e842b58a94809700dc0c1828b006a34e4021866308c2005c49e800f08860d3c02381e1148a0b74449824f004230840258c8f06c60d7c2cb404b8ad2206c4e04017806e060c021800f0516005c0b58167009602445ee80f88123178c1318296809700dc0b3834f09a6012c2f184e719d2063407c404b806e059c0b5829717ba0962011cd630356020200bc0370306010c331800f088605541458035069e011c0f0827109a634e45c884290046005c2f184e7191e1f3402587950745012e1a7804703c200d469c8c8f17222bfc1ee804b03f61e32025c03502aa056c61080f9015e0d7c0b4887903fa0f2a00bc03703060a2c021800f0cc60554230803506122e44011822f002e10a4221804718aa06140258207052d012e1a780370306010c3318c21051631540c7822f172200d469c800f008e07840aa84d306ca0acc1318525191e02bc1af804b011f2f4c040404b8886034c2cb4023806e055423080350612005c69c834f008e078426980230bc6139c6748c8f0316057411a4023806e055423080350612005c33184290886011c62a8171030a084c0b48091017a0ddc0568596802f011c01a834f043e224c107802102e230842f1890907a9003e01b828b08c2010c0c18663011e16b4011800f059a005c53c834f008e0784269814b0756344c6038125003e012a00bc2cd0cc60d3c02381e1006a134c69c814b0756348c60383770ea2051400f8369187a103a007c03700fa0554230803506120d3c02381e1001e005c53c819d069e011c0f0807b09a60eac603801f02fa178c2738c8f070a042415284030335005e33184d31a720eac603801f0042324c1bb8369191e178c30685b915fe0e5c38c81f70e3d003e01b807d02aa118401a8309069e011c0f084d3001e05ac0ce80cf14f2139c00b83ab052e323c1a18b9f103e0e242b140cf806e00d41a7804703c20554230830900fa003c0b3816b09a613d42f180f9065a0d0c1378294801f198c2698d390756301c0108c9306ee04d4273800f019d04d63ca80cf872e1c8a011c0370306010c33184610516023c2d68023087e00dc1a7807b059a033c2738663026a05ac125818f0d3e195a125c0370cc610a40b3816b069e0b3403d80cf0296139c03e829d02aa118401a83090cc6096418f87d70fa61f6c393861d072d04d61668037006a34e409440cf89a604d427a40238306010c331843f05160d3c03d81830086198c269802309ea033c2f182270c2a066a011c0370306010c331828b0852118404785ad02b6136c273824b02d6059c14b87a103d609643c687d70fb616dc01142599842173407c424b89ce00dc0c180430cc60a2c2148461011e16b40c2818f03d60f42103c213012106163c6874b001e081a0b8c171052e008413785cd184104a61a7804703c20a9c5bd8054819f00dc0c1804305160d3c02381e109a613d42f18c8f0306010c01b8663051611841a7808f0b5a011c1e887950939023e5c880b4808700dc230834f0516011c0f080350306134c18e831909d213b45ed808f0086033c5ce84450c0e062c09485b1030a02941258324819f053c067817d82d60a7a067c047006a23e205ac1a3041e0b44067825880870a2c0478037030602d4094804282a705f411a4043806e00d40238bdb069e0784274833706320d3c01b84d30102010c3068c8f070a2734097840c825300dc0c1828b006a011c27681a3041e0ff414f40b5806a011c5ed8319063a0d3c0f0837b068604a45c8860d191e0e144e6840d16f602d40928d13046a0b4412c408f83060f84047837f0881023e01b846107fe0a2c2d884d3069e13a41f080a5006a011c5ed84ed063a07841fc82dd0cd2023c3018153191e08d41c3827c87f300dc14584d3069e13a41f080a5006a011c5ed831d02960c921facd2305a60f441bb83f5012610041fc88f08803)) (q (ReplayFast.packedGroup 6 0x540068ce309e2116c230807f008e00fc5b88bd900ce0bdc0d7800e807f16ac214843f05722bfc0f38090802b028c04d80a309e2118400680150666322418d8875065e30646648045059a0c0c03a803e808b13c40068ca1053e03ec0b5848b16a10056051830301a60b340a580451a26013c00a8bca809f021c175401581a60b3461280a306060114689800d03ce00d42788167002a05ac230893d059a003469084f1053a09bc2b4837d029e013a022c0d305a2028c18182cd008a00d404a404f801a1264027811907b60be41408a0f16c6076c58040e1856e037607d8bca81a7028c00684f108c2034c10f85ad179615fc07d40d3801a185c07040a3984a338c17784f108c22c7c051833319120c6c1978c1909ae0fa41b080d305a20b340a480dd0cee09bc0e9829c81a70a7c40a81d2814713c4230845b19c60034051832f1832039449e82d1059a19dc069814b029e10a41fa40e5801a028c2e380e189e211842d580fb07a1034e5b88bf902d9028e278846108b6338c00684f5063a028c49e82d1059a19dc214843f00fe052c1fa8b7102da333468940a389e211842d58429087e0f4a027c04f014603b451d40cf834e20c2066ccff04c902f66808998816b2e440b740af866a0882056c45b059500de1a385108057215c5ad402180b21aaa006c02b006e117c05682c10662003463c8020815b00dc015845f0a8602b40d384c7006e00ac22f8543014a30aa056c331001a356a052cc111702069400940a3809e03d40768a1680c7053c0ce842900c5024e2b38bb0807f077c01f409190d608ec4384075806a068c0b383831a25006e5d6888310fe006a00bc05f05b2005a039c233139e042c592405f85b2205a027c9e1132203c44cf404b82060a5c587402180422bbc4e481b5159900fe01a8c6100aa09143644021804227140df8ac6805700341c840218366072c4dc401f8922273c52c80f3161d005e06d84fa801f10fc051400d806e134c1a7800f0dfa150c23787cd002e003411486dd03c500361a7846f187616fc2a184d30f9a236c22f8155003e09cc3038173097e30442c0800d180615ca00fc543069e134c23787cd1876236c22f86fd02aa314c1868b8d0c9a14740cb81a502e60e1c40e4017801e150c6158036801f29e41a780170516011c0f0800f003e17842f8803702aa0eca00fc00f002e0794030805f0102003c1998be3002f00dc1458035001e0f2400b822b044e08a401c893103562df44a6891d122e238409c81e30e69005e1a7828b008e078401b800f02aa005c00f85f10bd617842fa8b590ae60b6c0238333029e21041f2401f802e003c00f890d069e0a2c02381e1006e003c199815509a60b6c69e8ce508c22d640ff8080803f005c1a7828b008e078401b800f0666055400f820d08c22d64059401f801e005c19980b309a6003c01b83c7069e0a2c02381e1078a323c00b83c91a7a09ac2c3815516b201f40a783e70b2633241b98277003e2cec01580ef04f1007e0778232802f00fc030805f01020d3c145804703c2003c02585f1006e05542f08573007e008400f8017006a013c273817902ea091c1708200809f003c0258017007e0ccc26984f3001e00dc14580350bd6328c02783c9172e011c039814d17a20a12039c05f0f2a08e2027cb1115de2c6c3ca853f07c605343d887f107621c3a025c00f121a003c19984d309ee00fc00b803708c216ac145800f0666315402f834f05aa14541a0403f869e0a2c02381e1006e003c199815509a6299c60383c7078a323c27b402b88362d2a012c41d08622c0a00bc34f0516011c0f08037001e0ccc0aa84d31a7a17d43318c8908c22d64697834f0aca011c14d829f07d61e84109816b173616e417b8aff0a2e005c0fb81ef0e75005e3a181ed0eb9003e01b8155069e134c0c1828b006a011c0f0800f0582341c00b803f088a009412682dd05620abc052802b04a6095c0914025806e0b0422280351a0e0d3c02381e102aa0094307802b009615cc1c28692809708542f98297056a094a012c0370096068c012404b806e00d4683884519e630941a7804703c202040988152807f00dc0c1800f0096309412682c1002e01cc221828b009e0d3c4ca809100ea0abc01f4091849a0b040ad84d30026141c3fe8bad177e0a3c15f8cfb09e2038412f80e502fd012e0c1800f002e0a2c02580470df6024c1b18091015a13ac61081ff17bd02b626984f305c60cdc0404093806e00d4683834f008e07840aa83b70123134c15f808106ca0a6a025c183001e005c145804b00eb00dc01a8d07069e011c0f08d130346055416a86fb019a0e1c1e08517184a00fa025c03703060a2c0078845069e011c0f080351a0e33cc11a8ccf03e9005e01b828b006a060c0078d0705820d3c02381e102aa050400b837702de02d40258025069e183c095802b0ae60e146a0402b89a6178c131820a804b00d46838845069e011c0f08152802f00dc0c1828b001e050401a8d07108a0b041a7804703c2055400b802b059a2dec6898887087e10a41bb809102f201d4012811d192a06242f98cfa8123011c01a8165050e061a03ac02b006e0a2c01a834f008e078400781830282211468382cd058210a421f888700fa018e5bd8075109e0ee4405402b8306003c160843f0055012e10a85f30b2900ae01b81550306) (ReplayFast.packedGroup 6 0x79c4524045808a2752024c30712f1008e35b80230d6100f61a880490bf60cec21086b1007a142c35681d508d21bbc1fd82f6808b2bdc014c1b515a900660258029008a0062025c029067200a4579404580f2274201ec351009214c421083470bf61adc358850b0dae1ab42348b6705ee0c441d640298052006403d830700f200de4a881b512d100a6183801900f625b2012c00d15f9006600c8b330032186c006804b004a17ec02285330052309401e8b110586079c0ec804e805314cc2fd81d90c36003401b8b110586013c656802911a5013e4578d21114100de30d800d184a2f4c01b807d0afe105c457897f158221740c886d91131012e00c861b14f22744007839e808b006457940258032007e0068b388033007c30d8039001e006455b81b115a9007e57b80198032186c01c800f003e009401e804b009e01140d981c513dd013e01e807d0bf614c419d842103b6013c1ad86b70d621b5c33f850f11ca307c268810d00a20714037895480a301f44b3404f98e62dda025c61b0072003c00c8025007a2bbc55381b9158900f619b85f517a6322458f84f109ae0fa40a380e8804b007c2fd85310842006430d8039001e0034012803d006e17ec298833b08420d6c35b86c5008a174c0d989fa808b09444f84037866e00dc43a88f5029e07bc469403d8bf614c4210861b03b600dc2fd8531007a07145898c870d6201f433f8b7712e100f62108ab5155a321c35a85d2806f0cdc5e9887511ea22bc0a7885d11a61b640fb8898804b27f400c801f001a14c419d8af5190e1ac433f807d12da00f4146401f8c3600e4007800d15fa2af400dc1b115b5006600c89d50c3600e4007801900362bda00cc0190aa6270c1348019801a186c01c800f0032005c298833b08422a9c00f898500fe076c1ad82f90d6e1ac44d880238dae1ab401b401f836a27bc19d853108420d6c35886ad0d6e1b5c17c807f03b62d9c2648c89006e074200cc61b0072003c00c8af713aa006e0e38ab680330bb4006861b0072003c00b853119020d6c35b86d7003200340558b6709a20aa44db4019954e0a0c4d7401795fa276c008c1c71579003e612800f00fe004400b80cf07a1005e01a8caf034e2cec17c8069165d004603f8035001e00442fa801b01961ba400c81a7002e053c5f9822f071a1b0200bc00f002201fc00d80cb0032069c0068017006a1ba42f88333178201140b589bd182d0066008801b00fe00d406586e9001e17c42fa85e1066600641128c8f182d0066008801b002e01fc01a80cb001e00345e0802307c6006404e401b801e00442f885f500fe00345e0813b002e007c0d381a300a60144100801b008a0a440a78145044a012c19984f3182e15e41ae8024809700345e087f91a1217d40b680b700490116006801b0bea008c1f18277101a0ebc40c401f8022005c4188011001e17c42fa85e1066601fc01a800d178204ec00f8291029e05140a58791044a2efc22980ad16b215cc1f2835d00360096022872d04b60092022c8e910ce23d4410884d117e0fcc05485bb04f6035200fc011002e00340078bc100460534006800f1782004400b802307c6006c2fa81e7003e011416188cf10260ec4461404580fe00d454e80ea8047190c0ab80230c8218bc483402382ae190c4698627119d006e0258044802f003c03a85f10b55004603f800f001a006c148814f028a052c0088cc5002e008c02781a704820a445e085670b862dc4033804b05da213447888ef091e0652027c791001a005c01a804f08be2a7425f805f012611f2027c4290f222dac148800d1782013c02f8bb10ace170c23c8067090e012c0ca884c809f11841ba8d151381008e0a582131a46013c1668559013d005e156835700e5004600d814b028a053c007829100462dac658801117e608bc1bc89c080232efc658800d178210a40088017027900465df800d17822edc00885c301b6019c27d82890285008e00d800f177e052c0a2814f0522003403f8bc105a20b340618bb5004601440428c4f01be26f4031408586ee1fe4613816c80470034007801b029e0b445df807f01862ed40f384290046100445281ed110901ce2c085f7170216ac60881a508be206c634401b801a003c5e0801b001e01cc03ac45f014901ce657800e80d32f2454e4067829e051406f80f7107a046c31e862b10c101160338b34803710a421f8156802b14c457e400f985630940078333002a006c11280b3007f0ccc19583c7078a323c277401b87a2003c006801b01f61e642ce86110ad2156c2b3819f06b20ccc00680fb0b8e13bc30b822d17f601fc02381af05e9007e5888aef0d522c5c2d188cf112a07c4456401b803e2e4400d401f801a00fc03f400f984a0054007801f029e0514443800d1a420aac5e58233008a01a408282f900e5007e0078085003d019e296853b160d012e29f839b0a622c3200dc01b0605007e0078015016a13c4006888b003e019c0708102803f003c00a80b5001a13c4650846108b601d430b8c01057a32b410f8bcb00960864071801f05f203dc25282ff15f1007e00f8b288097040c561804a80eb003c05a80dc801f309403f800d002a003c67184f10f222fec16a4045846603dc44e8195084214e4185403f972200fc4418bad006a011c0bb82df0b5616cc17b855f044500fe18a8322801f))) (q (q (ReplayFast.packedGroup 6 0x13e02782f900fa009c4e7404f801e007400c804f19ce2c4403e81b30359013e027807b05f2280c00e800d001e006402782f900fa273c17c81b500aa2b7c19f82f90a7e10ac6468a2480ab01540da82f902422b7c17c86af0d661ac433c867f170a00044048a5880ab0be4596404f80f6281400e807d00aa274403d801f036a2b8c591804f192e28c202ac01d00fa003c00c800d02420ce44f189df13ca26841a283bf0d0a01744dd401d80fa007457d885b003b0074007853f10b2015401a843105f22cac64f81a7010e05340a583dc80ab216455289d88093076c0114043838e27ca014c02306b50076579807d0051003e03e8043009202dc00e8039001e058c04983a68093003c00e80b700720154049839300aa007405b8049001d024e023834d03c210ec0494049808e0d340f0843b00720b541788389070a01240da8352813f0c145a74055816e0be44e780b7004f0be4013401d803a2bec00e80b7001e270c57f8163008e0d340f0843b12620e9c62d82d507120e14238846d059e02fc09b402b86de109c053401d816e003c00e8055129e0be45a08b2b16aa011c1a683c30d8e10e44a3830505e20bcc5a68389070a00aa02ac055001e10ec05b8537003a01ec17c81cf13a6273c4898915130e0f0c023834d0d8e0c144eb86cb05e6276c617847103b622945bd83b5101d00ae238846d059e00ac2f3812c803b007405b800f019a2d541eb89b506ee0be421d8b2b0132027a066c055003a003c21d83d706ee02dc29b842711be0dbc0af40bf9a62177a04fc42711bd0076007801d15fe02dc04f80cb08760b4c0a8812b024a34c44988163069a2c841d3409f803a2bec0e0801d803a2d5402ac1cf13b9007605b81cd001e027c02a843b05a634c465580cb02a204ac1048125069a2c840238033003a2d0202ac1cf08760b4c69880cb02a2330c0958209024a0d3459080470066274c00ec68b003a21ec02a409f801e073405b80bf07ae032c21d82d302a204ac6988209013e32aa05fc3d7001e032c21d81cd05a605440958d31041202dc05f809f198502fe1eb800f019610ec0e682d302a204ac6988209017e027e023834d013e034433840bf816e14dc007843b05f2048452c80f5084e213205bc07d01462bca049cc5b01260b52051c33913a1027e1a68033019605440928b211932027c2c28a4081270e241c2804988da11c416780bf052500a601489d0807f00cc0eb4029839e0122007c07d001e270c01f800f008a00a401c809313ba24544664093801e01140068029007e276c4ea89d30a6a024c1bb898d0f661ebc4e98d510545024e4ea807b019600cc29a8915130e0be40ed89cf18522a744ce81a1019d00fe007839300532744007c07b008a033401c80a3001e2bfc21e8243074d003e01480cd008a003401c80a3007e024c29a800e81272d5c4a588cc807f033402280a3001a034c014800f801a00e432281c70d6200fc0078abe807f0be41998039087a17ac421885719be00fc0498a4b13e631d455640a3819a028c05b8af715ea27f449982f9005a2bc4513803301962a7404381a1154e00bc06785ff149d033e0658033019d02de05183a70199028e01480cd008a028c05b82f90066032c0e381b50506021c56740a3814602de0da8ad3005a288a051c00d01a60cec01c841b0c8a071c358867f0506003c1b88bbd016e028c62c800103962e1450040d38a6a14f45a740cf8826350c08f811d1161033619c8af2816f02dc58980f314b902de0858a50814732045068b4f14c62d245a18a570a7a045c2e08c86809f2bcc1a28a04808b01140278afa808b01140278af5016e2bcc57680a8808b02dc027804515e601dc0544045808a013c06680eb07ae11041de8af3082a27f402c80a315fa0e9c36580a8819b013c57980a900fa02de02789c3009e02ca051c529014502ce0e18ac4815b0c54190880081530c1c4b640918b3e0bd2027c04f0122041c67280a5957606c456c40998a6a14f45a986cb169902460278091020e0264672830712d206f44b04099809e041c672809881471f3c5f34091809e2164672809081370be41ca89ce812b0fdc49b4091812200c4620804e812710f434585ef05a619bc60082990436054415e8cbf0c320f1c400831518b6273c0e38ab0812307240e789ae8113022469680cc810b108c0424087834e2a72027c045009e2cdc043808d860e25f2043cb37010e282c03b8106810f0be45958b41082a0c145a686cb16a6112c358867f170a002411b4085811a112a03ac001170901be03781a8809f013c4734073836e2b3a027c045077a013c20a85370676216403a8085190e1acc22087cf07da01ca042c08500ff01dc03f40858a6e321c35882f9077a105419d81b7004229c45678adb022a0d241a7808389920ea203fc1b713ed01e603b86cb141901d60278859036e01f4039c30712d101be33982b10cd101a651183711499019e0db89b680a70ca44e8404b80960082027c1b715a1012e1a583f111c901260da8ae6803b10f42f7801c808b2ccc1d28af7168e2ccc0228049039e2752024c07d0091011657b804b009e0114576808280972d1c02780831666013c025805280c7076c5c5404b8d9614dc2208a5303922adc0d3888503da012a02fc1b715d5014e17c8b5d00a306dc570404f808a2ccc03b80488097) (ReplayFast.packedGroup 6 0x2ada00bc6b10cfe001c54f80bb021a043c5f48a4a800f012c5378a71036229d2000c021007a326c01080370092008401b803d001e2a3421982f91656026419f835b004200dc01e800f151a10cc17c8b2b0132030435986b10d721a2433f8695009e035c530800116a60d3c0038b47022a0ef4041801c800f0f5c0108037007a003c546843300860be4595809901820f3c00b8007163233f451b89b501fa2122003c13f018a04344d28a368003008401e8037001e2a3417c8b2b0132035c530808511ca2e145a3810d0002001c4d28097146d013e0108043015e308a024c0771415010e01080a5007b2bec010c03d039e008201ec0b30041009e0328066804300dc01e802100fe00f40298021806e013c010800f0092009c01e806b00aa0be402c804300c601cc01b80510d96017a031c03702c21b2c0db8a728087010c0428051036e00dc0238085067e2ba433e86b718461b5c18a851900c5014617c8050808700dc0078a89067e010a02ac05505f200dc0278049004e2bdc5788115190a1b2c3588afd0cfe02ec562405d80ee00da010c03d0042017401b80750362085a03ac03700ee27ca02ec03d0042014e01b807713f90086029804f0092009c02c8021022a3214358867f11ba0be4035805c804300dc00781610d9601545478021150d01ce08a8c850d6219fc46e805d806e02ac365807315e1016601b8aed0079015601b800f14e9014e0248ab703922bda01ec04f009200dc4ea833b009626ac01389c3190a0be435b86b1139e1b5c36589db007a261c026c05319dd0126027804d006e0164213805500ba01dc17c8537006e273c36589db19de0cf463e84690d6e1b5c0244069806e01dc4d5405d80b2015401b80771385015601b842700ba14dc0348055008e0d3436582f308d201d403c833d18fa1adc36b8ce1042e00da03ac33f036e317435b86d700c62b6a034c03700cf003c040405d806e109c17c8af1008e0d3436582f315fa11a463e86b70dae02c202cc037001e274c57a85e905f22c94023834d0d9601dc1798b43140e11a463e86bf00c5015617c8072809f0e9c0db8352809b01345768036809b019c4e1404b801e00da022c53515e1010e0218644806f0c1c01b896880871adc35886d7007b19fc0254037806e06dc0544037811a0c1c01b8c25015209244b04037860e00dc054403b86a201840ee838518d900ae2d0809080530954298803c804f149c022401f8cfe007a011c6790d1a345c624401f822a007418788dc803b0ef41a44019842633f400c82110aba303c13085f305390066109803a802f2ea41bb4013869a0b540238316801f01ec03e801700262bcc00c802305f22bc4007854915fe003457e89fd067e149c4e1801d19ce2bdc055801e804701f4009827f15dd00762938af500560074513401980fa004c42d8afa802f004c1d38af2802701ec011801700fa00a400c82f9199600d40078a790d96021c00981e7019205340a5804d0086167c25784a9004d00a600c802900fa0e4a014c017001e0054011804f0a9600a401fc1cb036a2b2a013c02716f500a600680288027069c01a8087029a032402184a9007e30cc009402780aa1534199802680ab17bc056868b0cda316c30588108087011c16a8d3511123012014c3330bd610f453c8ce71906200414d8c01078e0f1467d866d0b36323a013c5f50d41008e03e82fd036a071c54f401780fa01ec00b89d3036a2b4a00bc01905f2003c2938017130e273c19f802713b6076c01480430a922774215826d0d6e008c36b89d5069a0b54029c469009333844db40438032005c1c9402993b6076c19f82f9139e149c4ec802113aa0d3416a842708d2031c1ad4021867e321c1de80210d61009e00c809b002f00640078527002e014c17c8a030066032c1cc80870085005e00c800f002e149c0da802b1445005e02c804f0032003c2938033019600a42a48027010e005c0e38abe802f0cfc215826d002e012402a40298032003c00a8029177a072c1334029860a00a202cc0b9001d014e01589ec809f003c00680b88053071c55c401f884200a200ec0cb0066011c01f84b105aa34d41a68ca50fea222404e401980fa028a00ac551001a153a007c01f003a0034007801900f6013c21c8af3002a014a027c07d003e270c027801d001e007c0068015003a0034007807b00b2079c027801f15fa2bd456280ab067a1abc01584d10ece1acc513805b06e2293a02cc01f1386013c00e800f003e003400a801f001e186c00e8019009e10bc0068afd15ea2a9c19e802b005e316451380f50141013e579801f803a0034007801900f6007c29f804f0872014e0f380ab08622292027c07d001e007c29f804f003a006403d800d00a60cf402e81e700d2261c4e989b701561abc0d9805909a21d9c35989c70626016c1dd899d106e023c10883d9114501a6007801d001a006403d804f003e01740298069036a27da034c1b515a60cf429f842b191a1abc35986b10cf219fc5c28001101201a202ec05305f601ec02183ef1316015619e853f0856071c3578c8d0d661ac416286790cfe01d44044053802e276c01a853f168600ac51c80cb010e027a00fc07d003e014c4e8801d00f6076400785330c3606d402a80c3034e0d9a02ac00d0c3602d40f38ae50b4622b200fc01f0039013e027816315e6)) (q (ReplayFast.packedGroup 5 0x400280110012003c00a8013036a00a457f85eb058e000a00ac01109a20024002800f05f2025401b80610006000401c801506a233bc63681b508da2bdc01d8389070a067c2f880170a4e14c457f85a7086e01ba00bc0370012000c2198cef08e211a400282f9012a010419e803906b61acc35b86790dae049c2868a2703aa05ec69b40158022004e00282f9036a2bc2008c005001e0be40048003000200445628acf0052071c56e8a9f0bd60b1a008c0050042002401b8003000a0be45678c6d06a20254000833300c200e45628ad5153e00ec11e8385006a069c5d5803e801f00dc0078005179e29d2004c037004e001601b800500ee00240028037001e01a419e89c313a614d433e82f90039002601b800500ee00240088433006e001419e8003000227544e1853505f2273c1a88c5b19de0e0423489b719c20bf43698035010e1b0c408811300360b9c4ce401180020ccc01b800500c2000c01c835500ee08f448a89c305f2273c62d803b070a0bf401a81a71756006a004c037000a003c0344005800e00c44c3400380260e9c29a833d000200e401b801f00ca0be40128017012a0044005835b0d6619e435d868d036a049c0178009007e015c1388003000a2b4c493892b14460064526802307be341406c805b02220db41b5825d0b7a133c2ab4011874e007c17c8017012a00dc0208061004a000401c802f006a00443598679036a00fc09385f5159e288c1a882130116022405e829d053e0b9400a86670ace17340cc4011804a00441d3402f87160e9c0e3801e804b007c01b83a7001e2f3a00fc007072601741cc401d939e1adc36b804c803708c44e34017800e0e62009c001001a027a008c4330895002e09d842d0bd1002609d8001007200dc08080ff01ce287449f80191625001e0358037001e02040008c25000e00040068abd0002003400d8afc800f005c0098007027611040088535071e0be40358001001a00dc10e8af7008a0454038801f008e0014004800b0e6e1a1c036809702660e04513831705e9005e00b80110a6a14c457f852f05f2000401c80371266011457c89c3069a0cdc62d83850df1004e00885350026004429a803715da270a00bc0110a6a004e1348aa6802300440098001001a00dc4f589da8023004c00b8013000200340084017804a0002009c01d002e001c19f8013005e071c13a8af48027004c00ec01d007a115c018c0370062331c000403d800200dc4f589c2803b000401b89eb135d005e00b82a9003900860e38ac4803b004c00bc03715da0bf2009c00705f20cfc01b8ab108660d6c35986b10cf2049c5108017156a035c00f8a4b0026) (q (ReplayFast.packedGroup 3 0x1600089d080072b44000c001001a001400182e915f9000e17c80050006001c000800d006e276c03c8b2c800b0044002800f001600240da844b038e1acc0028679024e000c0008037153e288c22f81a70a0e00fa004c005001200dc001801519de11b4008800115ea2b140098af7005a289c019815908be069c28381bf15dd004e01b8009158a13440078003002a33bc238846d18da010401580010072005c1c483850a4e14c457f8019154e069c41880130b5215cc60c812f046a176c30283cd0b9e0acc3774019958a06ec0024015800a0be40328cf0802700dc00181a7000215242d388308023001400881b50ca6) (ReplayFast.packedGroup 1 0x20034002800b0012000c0d88c25000d003600081b50005002e0db800280030004579400980022cda003c0011565))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18007 : (runProg 6 (evenMask 217) (s18007,get4 s18007 0) p18007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h78 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7118 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2415,Z3234⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z5390,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1512,Z7440,Z1512,Z1512⟩,Z2648,Z3384⟩,⟨⟨Z686,Z5857,Z686,Z686⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z7661 u88 88) u104 104),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2811,Z4080⟩,⟨⟨(R u91 Z964 91),(R Z6858 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2170,(R u121 Z2973 121),Z4464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5038,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1380 91),(R (R Z7205 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2443,Z3267⟩,⟨⟨Z509,Z5538,Z509,Z509⟩,⟨Z1553,(R (R Z7493 u85 85) u104 104),Z1553,Z1553⟩,(R u36 Z2664 36),Z3595⟩,⟨⟨Z754,(R (R Z6362 u34 34) u98 98),Z754,Z754⟩,⟨(R u101 Z1895 101),Z7728,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2855,(R Z4148 u78 78)⟩,⟨⟨Z1025,(R Z6924 u104 104),Z1025,Z1025⟩,(R u44 (R u36 Z2231 36) 44),(R u121 (R u91 Z3041 91) 121),Z4550⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5120 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1401 27),(R Z7271 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2483 u104 104) u108 108),Z3283⟩,⟨⟨Z565,Z5718,Z565,Z565⟩,⟨Z1620,(R Z7540 u104 104),Z1620,Z1620⟩,(R Z2696 u100 100),Z3752⟩,⟨⟨(R Z803 u8 8),(R (R Z6554 u34 34) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1969 37),(R (R Z7756 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2884,Z4268⟩,⟨⟨(R u22 Z1104 22),(R Z6971 u88 88),(R u22 Z1104 22),(R u22 Z1104 22)⟩,(R u37 Z2291 37),(R u121 Z3136 121),Z4632⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5191 u78 78),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1476,(R (R Z7359 u34 34) u98 98),Z1476,Z1476⟩,Z2585,Z3307⟩,⟨⟨(R Z669 u78 78),Z5799,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1659,(R Z7600 u85 85),Z1659,Z1659⟩,(R u22 Z2768 22),Z3859⟩,⟨⟨Z898,(R (R Z6796 u34 34) u98 98),Z898,Z898⟩,⟨(R u121 Z2100 121),(R Z7803 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2934 121),Z4388⟩,⟨⟨Z1194,Z7003,Z1194,Z1194⟩,(R Z2353 u38 38),Z3192,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4905 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7133 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2427,Z3246⟩,⟨⟨(R u65 Z437 65),Z5401,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1517 22),(R (R Z7448 u34 34) u98 98),(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2652,Z3413⟩,⟨⟨Z690,Z5871,Z690,Z690⟩,⟨(R u36 Z1837 36),(R Z7673 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2824,Z4096⟩,⟨⟨(R u91 Z979 91),Z6901,(R u91 Z979 91),(R u91 Z979 91)⟩,Z2214,(R u121 Z2977 121),Z4520⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5077 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1384 91),(R Z7234 u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2447 44),Z3271⟩,⟨⟨(R u27 Z522 27),Z5570,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1571 27),(R Z7503 u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2674,Z3620⟩,⟨⟨Z759,(R (R (R Z6410 u34 34) u85 85) u98 98),Z759,Z759⟩,⟨(R u101 Z1899 101),(R (R Z7737 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2862,(R Z4164 u78 78)⟩,⟨⟨Z1035,Z6931,Z1035,Z1035⟩,(R u44 Z2235 44),Z3096,Z4596⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5161 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1423 91),Z7301,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2516 121),Z3292⟩,⟨⟨Z596,Z5735,Z596,Z596⟩,⟨Z1627,(R (R (R Z7570 u85 85) u88 88) u104 104),Z1627,Z1627⟩,Z2700,Z3763⟩,⟨⟨Z813,(R (R Z6562 u34 34) u98 98),Z813,Z813⟩,⟨(R u37 Z1973 37),(R (R Z7761 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2896,Z4284⟩,⟨⟨(R u22 Z1108 22),Z6983,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u101 Z2311 101),(R u121 Z3143 121),Z4648⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z5328,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1495 u85 85),Z7384,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2594,Z3311⟩,⟨⟨Z674,Z5819,Z674,Z674⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7618 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2791,Z3866⟩,⟨⟨Z918,(R (R (R Z6808 u34 34) u85 85) u98 98),Z918,Z918⟩,⟨Z2112,(R Z7811 u104 104),Z2112,Z2112⟩,(R u121 Z2940 121),Z4408⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z7023,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R Z2379 u78 78),Z3197,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4987,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1347,Z7173,Z1347,Z1347⟩,Z2434,Z3258⟩,⟨⟨Z455,Z5408,Z455,Z455⟩,⟨Z1530,(R (R Z7452 u34 34) u98 98),Z1530,Z1530⟩,Z2656,Z3465⟩,⟨⟨Z727,Z5994,Z727,Z727⟩,⟨(R u37 Z1885 37),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2831,Z4108⟩,⟨⟨Z1001,Z6908,Z1001,Z1001⟩,(R Z2221 u108 108),(R u121 Z2981 121),Z4532⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5085 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 Z2452 44),Z3275⟩,⟨⟨(R u91 Z546 91),Z5587,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1586 91),(R (R Z7522 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2680,Z3689⟩,⟨⟨Z770,(R (R (R Z6454 u34 34) u88 88) u98 98),Z770,Z770⟩,⟨(R u101 Z1904 101),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2867,(R Z4188 u78 78)⟩,⟨⟨(R u22 Z1096 22),Z6950,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u44 Z2239 44),(R Z3102 u108 108),Z4606⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5176 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1427 91),(R (R Z7343 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2562 u34 34),Z3296⟩,⟨⟨Z612,Z5748,Z612,Z612⟩,⟨Z1644,(R (R (R (R Z7589 u34 34) u85 85) u98 98) u104 104),Z1644,Z1644⟩,(R u37 Z2716 37),Z3818⟩,⟨⟨(R Z826 u78 78),(R (R Z6721 u34 34) u98 98),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u101 Z1997 101),(R (R Z7765 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2911 u88 88) u104 104),Z4296⟩,⟨⟨(R u22 Z1112 22),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u22 Z1112 22),(R u22 Z1112 22)⟩,(R u101 Z2320 101),Z3158,Z4660⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5366,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1500,(R (R (R Z7413 u34 34) u85 85) u98 98),Z1500,Z1500⟩,Z2630,Z3315⟩,⟨⟨Z678,Z5847,Z678,Z678⟩,⟨(R Z1813 u100 100),(R (R (R Z7643 u34 34) u88 88) u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2801 u86 86),Z3879⟩,⟨⟨(R Z930 u86 86),(R (R Z6829 u34 34) u98 98),(R Z930 u86 86),(R Z930 u86 86)⟩,Z2150,(R u121 Z2944 121),Z4424⟩,⟨⟨Z1206,Z7084,Z1206,Z1206⟩,Z2398,Z3201,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5025,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,Z7182,Z1356,Z1356⟩,Z2439,Z3263⟩,⟨⟨Z501,Z5414,Z501,Z501⟩,⟨(R Z1549 u78 78),Z7474,(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2660,Z3515⟩,⟨⟨Z747,(R (R Z6194 u34 34) u98 98),Z747,Z747⟩,⟨(R u101 Z1891 101),(R (R Z7694 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2840,(R Z4126 u78 78)⟩,⟨⟨Z1013,Z6917,Z1013,Z1013⟩,(R u44 Z2227 44),(R u57 (R u27 Z3012 27) 57),Z4542⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5112 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1396 27),(R (R Z7255 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2465,Z3279⟩,⟨⟨(R u91 Z555 91),Z5635,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1596 91),(R (R Z7527 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3696⟩,⟨⟨Z776,(R (R (R Z6538 u34 34) u98 98) u104 104),Z776,Z776⟩,⟨(R u37 Z1959 37),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2876,Z4244⟩,⟨⟨(R u22 Z1100 22),(R Z6962 u85 85),(R u22 Z1100 22),(R u22 Z1100 22)⟩,(R u44 (R u36 Z2243 36) 44),(R u57 Z3112 57),Z4616⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5187 u78 78),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1446,(R (R Z7353 u34 34) u98 98),Z1446,Z1446⟩,Z2568,Z3300⟩,⟨⟨Z643,Z5752,Z643,Z643⟩,⟨(R Z1654 u88 88),(R (R (R Z7594 u34 34) u85 85) u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u101 Z2740 101),Z3829⟩,⟨⟨(R Z878 u85 85),(R Z6785 u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z2009 u104 104),(R Z7771 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2930 121),Z4312⟩,⟨⟨Z1152,(R (R Z6998 u34 34) u98 98),Z1152,Z1152⟩,Z2336,Z3181,Z4668⟩⟩,⟨⟨⟨(R u72 Z381 72),Z5382,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1507,(R Z7428 u88 88),Z1507,Z1507⟩,Z2642,Z3373⟩,⟨⟨Z682,Z5851,Z682,Z682⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R (R Z7648 u34 34) u88 88) u98 98),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R Z2805 u86 86),Z3884⟩,⟨⟨(R Z934 u86 86),(R (R Z6843 u34 34) u98 98),(R Z934 u86 86),(R Z934 u86 86)⟩,(R Z2166 u108 108),(R u57 Z2950 57),Z4448⟩,⟨⟨(R u22 Z1214 22),(R (R Z7099 u85 85) u104 104),(R u22 Z1214 22),(R u22 Z1214 22)⟩,Z2406,Z3211,Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4728,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7128 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2418,Z3239⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z5394,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1513,(R (R Z7444 u34 34) u98 98),Z1513,Z1513⟩,Z2649,Z3388⟩,⟨⟨Z687,Z5863,Z687,Z687⟩,⟨(R u36 Z1828 36),(R (R Z7662 u88 88) u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2813,Z4088⟩,⟨⟨(R u91 Z967 91),(R Z6859 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2175 44),(R u121 Z2974 121),Z4468⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5039,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z7217 u34 34) u85 85) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2444,Z3268⟩,⟨⟨(R Z510 u78 78),Z5555,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1554 27),(R Z7495 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2665,Z3596⟩,⟨⟨Z755,(R (R Z6364 u34 34) u98 98),Z755,Z755⟩,⟨(R u101 Z1896 101),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2856,(R Z4154 u78 78)⟩,⟨⟨Z1029,Z6926,Z1029,Z1029⟩,(R u44 (R u36 Z2232 36) 44),(R u44 Z3069 44),Z4552⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5127 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1403 27),Z7278,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2485 u104 104),Z3284⟩,⟨⟨Z576,Z5721,Z576,Z576⟩,⟨Z1621,(R (R Z7567 u85 85) u88 88),Z1621,Z1621⟩,(R Z2697 u100 100),Z3754⟩,⟨⟨(R u72 Z808 72),(R (R Z6556 u34 34) u98 98),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u37 Z1970 37),(R (R Z7757 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2886,Z4270⟩,⟨⟨(R u22 Z1105 22),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u101 Z2304 101),(R u121 Z3137 121),Z4636⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5192 u78 78),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1477,(R (R Z7360 u34 34) u98 98),Z1477,Z1477⟩,(R Z2588 u98 98),Z3308⟩,⟨⟨Z670,Z5800,Z670,Z670⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7606 u85 85) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u22 Z2771 22),Z3861⟩,⟨⟨(R u22 Z901 22),Z6797,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u121 Z2102 121),(R Z7806 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2935 121),Z4396⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z7010 u104 104),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2367,Z3193,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4914 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1329,(R (R Z7134 u34 34) u98 98),Z1329,Z1329⟩,Z2429,Z3247⟩,⟨⟨(R u65 Z441 65),Z5403,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1518 22),(R (R Z7449 u34 34) u98 98),(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u36 Z2653 36),Z3441⟩,⟨⟨Z691,Z5872,Z691,Z691⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z7674 u88 88),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2827,Z4100⟩,⟨⟨(R u91 Z980 91),Z6902,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2217 u108 108),(R u121 Z2978 121),Z4524⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5081 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1385 91),(R (R Z7238 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2449,Z3272⟩,⟨⟨(R u27 Z531 27),Z5571,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1580 91),(R (R Z7504 u88 88) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2675,Z3661⟩,⟨⟨Z760,(R (R (R Z6411 u34 34) u85 85) u98 98),Z760,Z760⟩,⟨(R u101 Z1901 101),(R (R Z7738 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2863,(R Z4176 u78 78)⟩,⟨⟨(R Z1036 u88 88),(R (R Z6936 u34 34) u98 98),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u44 Z2236 44),(R Z3099 u108 108),Z4600⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5172 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1424 91),(R (R Z7310 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2529 121),Z3293⟩,⟨⟨Z602,Z5736,Z602,Z602⟩,⟨Z1628,(R (R (R Z7578 u34 34) u85 85) u98 98),Z1628,Z1628⟩,(R u37 Z2703 37),Z3778⟩,⟨⟨(R u72 Z820 72),(R (R Z6564 u34 34) u98 98),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u37 Z1974 37),(R (R Z7762 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z2908 u88 88) u104 104),Z4286⟩,⟨⟨(R u22 Z1109 22),Z6986,(R u22 Z1109 22),(R u22 Z1109 22)⟩,(R u101 Z2313 101),(R u121 Z3144 121),Z4656⟩⟩,⟨⟨⟨Z300,Z5333,Z300,Z300⟩,⟨Z1496,Z7386,Z1496,Z1496⟩,Z2600,Z3312⟩,⟨⟨Z675,Z5820,Z675,Z675⟩,⟨(R u36 Z1773 36),(R Z7625 u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2793,Z3868⟩,⟨⟨Z924,(R (R Z6810 u85 85) u104 104),Z924,Z924⟩,⟨(R u44 Z2118 44),Z7836,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2941 121),Z4412⟩,⟨⟨(R Z1199 u88 88),Z7026,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2380 u78 78),Z3198,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1350,Z7177,Z1350,Z1350⟩,(R u44 Z2436 44),Z3259⟩,⟨⟨Z459,Z5409,Z459,Z459⟩,⟨Z1539,(R Z7462 u104 104),Z1539,Z1539⟩,(R u36 Z2657 36),Z3472⟩,⟨⟨Z728,(R (R Z6062 u34 34) u98 98),Z728,Z728⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7691 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2834,Z4112⟩,⟨⟨Z1002,(R Z6909 u104 104),Z1002,Z1002⟩,(R u44 Z2224 44),(R u121 Z2982 121),Z4536⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5104 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1390 91),(R (R Z7251 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2453 44),Z3276⟩,⟨⟨(R u91 Z548 91),Z5596,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1590 91),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2682,Z3690⟩,⟨⟨Z772,(R (R (R Z6456 u34 34) u88 88) u98 98),Z772,Z772⟩,⟨(R u101 Z1939 101),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2868,Z4192⟩,⟨⟨(R u22 Z1097 22),(R (R Z6959 u85 85) u88 88),(R u22 Z1097 22),(R u22 Z1097 22)⟩,(R u44 (R u36 Z2240 36) 44),(R Z3103 u108 108),Z4607⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5177 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1428 91),Z7347,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2563,Z3297⟩,⟨⟨(R Z614 u108 108),Z5749,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1648,(R (R (R Z7591 u34 34) u85 85) u98 98),Z1648,Z1648⟩,(R u101 Z2729 101),Z3822⟩,⟨⟨(R u65 Z859 65),(R Z6740 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1998 101),(R (R Z7766 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2916 57),Z4300⟩,⟨⟨(R u22 Z1115 22),(R (R Z6995 u34 34) u98 98),(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R u101 Z2322 101),Z3174,Z4662⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5369,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1501,(R Z7421 u85 85),Z1501,Z1501⟩,Z2632,Z3316⟩,⟨⟨Z679,Z5848,Z679,Z679⟩,⟨(R Z1814 u100 100),(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2802 u86 86),Z3880⟩,⟨⟨(R Z931 u86 86),(R (R Z6839 u34 34) u98 98),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2162,(R u121 Z2945 121),Z4428⟩,⟨⟨Z1208,(R (R Z7085 u34 34) u98 98),Z1208,Z1208⟩,Z2401,Z3202,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5026,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1357,Z7187,Z1357,Z1357⟩,(R u44 Z2440 44),Z3264⟩,⟨⟨(R Z506 u78 78),Z5415,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1550 u78 78) u86 86),Z7478,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,(R u36 Z2661 36),Z3564⟩,⟨⟨Z749,(R (R Z6254 u34 34) u98 98),Z749,Z749⟩,⟨(R u101 Z1892 101),(R (R Z7696 u34 34) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2841,(R Z4128 u78 78)⟩,⟨⟨Z1014,Z6921,Z1014,Z1014⟩,(R u44 (R u36 Z2228 36) 44),(R u121 (R u91 Z3029 91) 121),Z4544⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5113 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1398 27),Z7259,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2471,Z3280⟩,⟨⟨(R u91 Z557 91),Z5636,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1597 91),(R (R Z7528 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2691,Z3743⟩,⟨⟨Z777,(R (R (R Z6540 u34 34) u98 98) u104 104),Z777,Z777⟩,⟨(R u37 Z1960 37),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2877,Z4258⟩,⟨⟨(R u22 Z1101 22),(R (R Z6963 u85 85) u104 104),(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z2276,(R u57 Z3118 57),Z4620⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5188 u78 78),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1455,(R (R (R Z7354 u34 34) u98 98) u104 104),Z1455,Z1455⟩,Z2574,Z3302⟩,⟨⟨(R Z665 u78 78),Z5789,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1656 u88 88),(R (R (R Z7595 u34 34) u85 85) u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2753,Z3830⟩,⟨⟨Z883,(R Z6793 u85 85),Z883,Z883⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7774 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2931 121),Z4372⟩,⟨⟨Z1158,(R (R Z6999 u34 34) u98 98),Z1158,Z1158⟩,Z2342,Z3186,Z4670⟩⟩,⟨⟨⟨(R u72 Z384 72),Z5383,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u22 Z1508 22),(R Z7429 u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2644,Z3376⟩,⟨⟨Z683,Z5852,Z683,Z683⟩,⟨(R u36 Z1824 36),(R (R (R Z7649 u34 34) u88 88) u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2806,Z3890⟩,⟨⟨(R Z935 u86 86),(R (R Z6844 u34 34) u98 98),(R Z935 u86 86),(R Z935 u86 86)⟩,(R (R Z2167 u98 98) u108 108),(R u57 Z2951 57),Z4452⟩,⟨⟨(R u22 Z1216 22),(R Z7101 u85 85),(R u22 Z1216 22),(R u22 Z1216 22)⟩,Z2407,Z3219,Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4730,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2420,Z3240⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z5399,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u22 Z1514 22),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u36 Z2650 36),Z3390⟩,⟨⟨Z688,Z5869,Z688,Z688⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z7663 u88 88) u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2815,Z4092⟩,⟨⟨(R u91 Z971 91),Z6887,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2207,(R u121 Z2975 121),Z4472⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5074 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1382 91),(R Z7218 u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2445,Z3269⟩,⟨⟨(R Z511 u78 78),Z5568,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1560 27),(R Z7498 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u36 Z2666 36),Z3613⟩,⟨⟨Z757,Z6366,Z757,Z757⟩,⟨(R u101 Z1897 101),(R (R Z7735 u34 34) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2858,(R Z4160 u78 78)⟩,⟨⟨Z1030,Z6927,Z1030,Z1030⟩,(R u44 Z2233 44),Z3074,Z4592⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5131 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1421 91),Z7282,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2487 u104 104) u108 108),Z3288⟩,⟨⟨(R u44 Z578 44),Z5722,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1622,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),Z1622,Z1622⟩,(R Z2698 u100 100),Z3756⟩,⟨⟨(R u72 Z811 72),(R (R Z6558 u34 34) u98 98),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u37 Z1971 37),(R (R Z7759 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2887,Z4272⟩,⟨⟨(R u22 Z1106 22),(R Z6973 u88 88),(R u22 Z1106 22),(R u22 Z1106 22)⟩,(R u101 Z2307 101),(R u121 Z3138 121),Z4640⟩⟩,⟨⟨⟨Z247,Z5196,Z247,Z247⟩,⟨Z1483,(R Z7371 u104 104),Z1483,Z1483⟩,(R Z2591 u98 98),Z3309⟩,⟨⟨Z672,Z5811,Z672,Z672⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7608 u85 85) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2781,Z3862⟩,⟨⟨Z911,(R Z6798 u104 104),Z911,Z911⟩,⟨(R u121 Z2106 121),(R Z7807 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2937 121),Z4404⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z7014 u104 104),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2377 u78 78),Z3195,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4917 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,(R (R Z7135 u34 34) u98 98),Z1330,Z1330⟩,Z2430,Z3251⟩,⟨⟨(R u65 Z443 65),Z5404,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,(R (R Z7450 u34 34) u98 98),Z1519,Z1519⟩,Z2654,Z3443⟩,⟨⟨Z724,(R (R Z5990 u34 34) u98 98),Z724,Z724⟩,⟨(R u37 Z1879 37),(R Z7683 u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2829,Z4104⟩,⟨⟨Z985,Z6906,Z985,Z985⟩,(R Z2219 u108 108),(R u121 Z2979 121),Z4526⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5083 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1387 91),Z7242,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2450,Z3273⟩,⟨⟨(R u91 Z541 91),Z5581,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1584 91),(R (R Z7512 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2677,Z3663⟩,⟨⟨Z764,(R (R (R Z6412 u34 34) u85 85) u98 98),Z764,Z764⟩,⟨(R u101 Z1902 101),(R (R Z7739 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2864,(R Z4178 u78 78)⟩,⟨⟨(R Z1038 u88 88),Z6940,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u44 (R u36 Z2237 36) 44),Z3100,Z4604⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5174 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2537,Z3294⟩,⟨⟨Z605,Z5737,Z605,Z605⟩,⟨Z1635,(R Z7579 u85 85),Z1635,Z1635⟩,(R u37 Z2710 37),Z3780⟩,⟨⟨(R u72 Z821 72),(R Z6610 u104 104),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 Z1995 101),(R (R Z7763 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2909 u88 88) u104 104),Z4288⟩,⟨⟨(R u22 Z1110 22),Z6988,(R u22 Z1110 22),(R u22 Z1110 22)⟩,(R u101 Z2316 101),(R u121 Z3150 121),Z4658⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5345,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1498 u85 85),Z7394,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2623,Z3313⟩,⟨⟨Z676,Z5840,Z676,Z676⟩,⟨Z1811,(R Z7629 u85 85),Z1811,Z1811⟩,Z2796,Z3874⟩,⟨⟨Z925,(R (R (R Z6819 u34 34) u88 88) u98 98),Z925,Z925⟩,⟨(R u44 Z2129 44),Z7839,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2942 121),Z4416⟩,⟨⟨(R u22 Z1202 22),(R (R Z7043 u34 34) u98 98),(R u22 Z1202 22),(R u22 Z1202 22)⟩,(R Z2381 u78 78),Z3199,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5021,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1351,(R (R Z7178 u34 34) u98 98),Z1351,Z1351⟩,Z2437,Z3260⟩,⟨⟨Z475,Z5412,Z475,Z475⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z7463 u104 104),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,Z2658,Z3475⟩,⟨⟨Z733,(R (R Z6064 u34 34) u98 98),Z733,Z733⟩,⟨(R u101 Z1889 101),(R (R Z7692 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2837,Z4116⟩,⟨⟨Z1005,Z6911,Z1005,Z1005⟩,(R u44 (R u36 Z2225 36) 44),Z2998,Z4538⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5108 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1393 91),(R (R Z7253 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2455,Z3277⟩,⟨⟨(R u91 Z550 91),Z5601,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1591 91),(R (R Z7525 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2684,Z3692⟩,⟨⟨Z774,(R (R Z6534 u34 34) u98 98),Z774,Z774⟩,⟨(R u101 Z1940 101),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2869,Z4198⟩,⟨⟨(R u22 Z1098 22),(R Z6960 u85 85),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u44 (R u36 Z2241 36) 44),Z3105,Z4608⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5183 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1429 91),Z7349,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2564 u34 34),Z3298⟩,⟨⟨Z621,Z5750,Z621,Z621⟩,⟨Z1651,(R (R (R Z7592 u34 34) u85 85) u98 98),Z1651,Z1651⟩,(R u101 Z2732 101),Z3823⟩,⟨⟨(R u65 Z866 65),Z6765,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1999 101),(R (R Z7767 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2923 57),Z4304⟩,⟨⟨Z1148,(R (R Z6996 u34 34) u98 98),Z1148,Z1148⟩,Z2325,Z3178,Z4664⟩⟩,⟨⟨⟨Z352,Z5370,Z352,Z352⟩,⟨(R u22 Z1502 22),(R (R (R Z7424 u34 34) u88 88) u98 98),(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2639,Z3339⟩,⟨⟨Z680,Z5849,Z680,Z680⟩,⟨(R Z1815 u100 100),(R (R (R Z7646 u34 34) u88 88) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2803 u86 86),Z3881⟩,⟨⟨(R Z932 u86 86),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z932 u86 86),(R Z932 u86 86)⟩,(R (R Z2164 u98 98) u108 108),(R u57 Z2947 57),Z4440⟩,⟨⟨Z1210,(R Z7096 u85 85),Z1210,Z1210⟩,Z2403,Z3204,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5029,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1378 91),(R (R Z7192 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2441 44),Z3265⟩,⟨⟨(R Z507 u78 78),Z5417,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1551 u78 78) u86 86),Z7482,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2662,Z3566⟩,⟨⟨Z751,(R Z6262 u104 104),Z751,Z751⟩,⟨(R u101 Z1893 101),Z7719,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2850,(R Z4136 u78 78)⟩,⟨⟨Z1018,(R (R Z6922 u34 34) u98 98),Z1018,Z1018⟩,(R u44 Z2229 44),(R u121 (R u91 Z3038 91) 121),Z4546⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5115 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1399 27),(R Z7266 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2477,Z3281⟩,⟨⟨(R u91 Z558 91),Z5661,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1598 91),(R (R Z7529 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2694 u100 100),Z3746⟩,⟨⟨(R Z799 u8 8),(R (R Z6546 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1961 37),(R (R Z7754 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2878,Z4260⟩,⟨⟨(R u22 Z1102 22),(R Z6968 u85 85),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u37 Z2278 37),(R u57 Z3123 57),Z4624⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5189 u78 78),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1469,(R (R Z7356 u34 34) u98 98),Z1469,Z1469⟩,Z2578,Z3303⟩,⟨⟨(R Z666 u78 78),Z5793,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1657 u88 88),(R (R (R Z7596 u34 34) u85 85) u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2764,Z3841⟩,⟨⟨(R u22 Z894 22),(R Z6794 u88 88),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u121 Z2093 121),Z7788,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2932 121),Z4378⟩,⟨⟨Z1164,(R (R Z7000 u34 34) u98 98),Z1164,Z1164⟩,Z2348,Z3187,Z4672⟩⟩,⟨⟨⟨(R u72 Z390 72),Z5386,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u22 Z1509 22),(R (R Z7434 u34 34) u98 98),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2646,Z3380⟩,⟨⟨Z684,Z5853,Z684,Z684⟩,⟨(R u36 Z1825 36),(R (R (R Z7650 u34 34) u88 88) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2808,Z3891⟩,⟨⟨Z936,(R (R Z6845 u34 34) u98 98),Z936,Z936⟩,(R Z2168 u98 98),(R u57 Z2953 57),Z4456⟩,⟨⟨Z1219,(R (R (R Z7108 u34 34) u88 88) u98 98),Z1219,Z1219⟩,Z2409,Z3225,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4732,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7131 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2421,Z3245⟩,⟨⟨(R u65 Z434 65),Z5400,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1515 22),(R (R Z7447 u34 34) u98 98),(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2651,Z3412⟩,⟨⟨Z689,Z5870,Z689,Z689⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z7665 u88 88) u104 104),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2821,Z4094⟩,⟨⟨(R u91 Z977 91),(R (R Z6891 u34 34) u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2211,(R u121 Z2976 121),Z4508⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5076 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1383 91),(R (R (R Z7228 u34 34) u88 88) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2446 44),Z3270⟩,⟨⟨Z512,Z5569,Z512,Z512⟩,⟨(R u27 Z1565 27),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u36 Z2667 36),Z3615⟩,⟨⟨Z758,(R (R (R Z6409 u34 34) u85 85) u98 98),Z758,Z758⟩,⟨(R u101 Z1898 101),(R (R Z7736 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2859,(R Z4162 u78 78)⟩,⟨⟨Z1031,Z6928,Z1031,Z1031⟩,(R u44 (R u36 Z2234 36) 44),Z3089,Z4594⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5141 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1422 91),(R (R Z7297 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2490 57),Z3291⟩,⟨⟨Z593,Z5734,Z593,Z593⟩,⟨Z1626,(R (R Z7569 u85 85) u88 88),Z1626,Z1626⟩,(R Z2699 u100 100),Z3757⟩,⟨⟨(R u72 Z812 72),(R (R Z6560 u34 34) u98 98),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u37 Z1972 37),(R (R Z7760 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2890,Z4280⟩,⟨⟨(R u22 Z1107 22),(R (R Z6982 u34 34) u98 98),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u101 Z2310 101),(R u121 Z3142 121),Z4644⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5294,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1494 u85 85),Z7383,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2592 u98 98),Z3310⟩,⟨⟨Z673,Z5814,Z673,Z673⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7609 u85 85) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2790,Z3864⟩,⟨⟨Z913,(R Z6807 u85 85),Z913,Z913⟩,⟨(R u121 Z2109 121),(R Z7810 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2939 121),Z4407⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z7022,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R Z2378 u78 78),Z3196,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4975,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1344,(R Z7146 u104 104),Z1344,Z1344⟩,Z2432,Z3257⟩,⟨⟨(R u65 Z447 65),Z5405,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1527,(R (R Z7451 u34 34) u98 98),Z1527,Z1527⟩,(R u36 Z2655 36),Z3463⟩,⟨⟨Z726,(R (R Z5992 u34 34) u98 98),Z726,Z726⟩,⟨(R u37 Z1880 37),(R (R Z7688 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2830,Z4106⟩,⟨⟨Z989,(R (R Z6907 u34 34) u98 98),Z989,Z989⟩,(R Z2220 u108 108),(R u121 Z2980 121),Z4528⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5084 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1388 91),Z7244,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2451,Z3274⟩,⟨⟨(R u91 Z544 91),Z5583,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1585 91),Z7513,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2678,Z3670⟩,⟨⟨Z768,(R (R Z6418 u85 85) u104 104),Z768,Z768⟩,⟨(R u101 Z1903 101),(R (R Z7740 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2865,(R Z4180 u78 78)⟩,⟨⟨(R Z1041 u88 88),(R (R Z6949 u34 34) u98 98),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u44 (R u36 Z2238 36) 44),(R Z3101 u108 108),Z4605⟩⟩,⟨⟨⟨Z141,(R Z5175 u78 78),Z141,Z141⟩,⟨(R u91 Z1426 91),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2541,Z3295⟩,⟨⟨Z608,Z5747,Z608,Z608⟩,⟨Z1642,(R (R (R Z7588 u34 34) u85 85) u98 98),Z1642,Z1642⟩,(R u37 Z2712 37),Z3783⟩,⟨⟨(R u72 Z823 72),(R Z6618 u104 104),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u101 Z1996 101),(R (R Z7764 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2910 u88 88) u104 104),Z4292⟩,⟨⟨(R u22 Z1111 22),(R (R Z6992 u34 34) u98 98),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u101 Z2317 101),Z3155,Z4659⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5348,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1499 u85 85),(R (R Z7401 u34 34) u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2626,Z3314⟩,⟨⟨Z677,Z5843,Z677,Z677⟩,⟨(R Z1812 u100 100),(R (R (R Z7633 u34 34) u88 88) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2800,Z3875⟩,⟨⟨Z929,(R (R Z6821 u88 88) u104 104),Z929,Z929⟩,(R u44 Z2130 44),(R u121 Z2943 121),Z4420⟩,⟨⟨(R u22 Z1203 22),(R Z7082 u85 85),(R u22 Z1203 22),(R u22 Z1203 22)⟩,Z2382,Z3200,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5022,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,Z7179,Z1355,Z1355⟩,Z2438,Z3262⟩,⟨⟨Z481,Z5413,Z481,Z481⟩,⟨(R Z1548 u86 86),(R Z7467 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u36 Z2659 36),Z3512⟩,⟨⟨Z739,(R Z6138 u104 104),Z739,Z739⟩,⟨(R u101 Z1890 101),(R (R Z7693 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2839,Z4120⟩,⟨⟨Z1008,Z6916,Z1008,Z1008⟩,(R u44 Z2226 44),(R u57 (R u27 Z3003 27) 57),Z4540⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5111 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1395 27),(R (R Z7254 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2464,Z3278⟩,⟨⟨(R u91 Z554 91),Z5606,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1592 91),(R (R Z7526 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2686,Z3694⟩,⟨⟨Z775,(R (R Z6536 u34 34) u98 98),Z775,Z775⟩,⟨(R u101 Z1941 101),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2875,Z4227⟩,⟨⟨(R u22 Z1099 22),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u44 Z2242 44),(R u57 Z3106 57),Z4612⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5184 u78 78),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1430 91),Z7351,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2567 u34 34),Z3299⟩,⟨⟨Z640,Z5751,Z640,Z640⟩,⟨(R Z1653 u88 88),(R (R (R Z7593 u34 34) u85 85) u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u101 Z2734 101),Z3824⟩,⟨⟨(R u65 Z872 65),(R Z6771 u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z2000 101),(R (R Z7768 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2929 57),Z4308⟩,⟨⟨Z1151,(R (R Z6997 u34 34) u98 98),Z1151,Z1151⟩,Z2329,Z3180,Z4666⟩⟩,⟨⟨⟨(R u72 Z380 72),Z5372,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u22 Z1505 22),(R (R Z7426 u88 88) u104 104),(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2641,Z3372⟩,⟨⟨Z681,Z5850,Z681,Z681⟩,⟨Z1817,(R (R (R Z7647 u34 34) u88 88) u98 98),Z1817,Z1817⟩,(R Z2804 u86 86),Z3882⟩,⟨⟨Z933,(R (R Z6842 u34 34) u98 98),Z933,Z933⟩,(R (R Z2165 u98 98) u108 108),(R u57 Z2948 57),Z4442⟩,⟨⟨(R u22 Z1212 22),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u22 Z1212 22),(R u22 Z1212 22)⟩,Z2404,Z3207,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5033,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1379 91),Z7196,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2442 44),Z3266⟩,⟨⟨(R Z508 u78 78),Z5535,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R (R Z7491 u34 34) u85 85) u98 98),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,(R u36 Z2663 36),Z3570⟩,⟨⟨Z753,(R (R Z6310 u34 34) u98 98),Z753,Z753⟩,⟨(R u101 Z1894 101),Z7721,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2853,(R Z4146 u78 78)⟩,⟨⟨Z1019,Z6923,Z1019,Z1019⟩,(R u44 Z2230 44),(R u121 (R u91 Z3040 91) 121),Z4548⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5116 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1400 27),(R Z7267 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2482 u104 104) u108 108),Z3282⟩,⟨⟨Z560,Z5689,Z560,Z560⟩,⟨Z1606,(R (R Z7530 u34 34) u98 98),Z1606,Z1606⟩,Z2695,Z3750⟩,⟨⟨(R Z801 u8 8),(R (R Z6548 u34 34) u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1962 37),(R (R Z7755 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2879,Z4264⟩,⟨⟨(R u22 Z1103 22),(R Z6970 u85 85),(R u22 Z1103 22),(R u22 Z1103 22)⟩,(R u37 Z2285 37),(R u121 Z3132 121),Z4628⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5190 u78 78),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1470,(R (R Z7358 u34 34) u98 98),Z1470,Z1470⟩,Z2580,Z3304⟩,⟨⟨(R Z668 u78 78),Z5798,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1658 u88 88),(R Z7599 u85 85),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u22 Z2766 22),Z3858⟩,⟨⟨(R u22 Z896 22),Z6795,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u121 Z2096 121),Z7789,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2933 121),Z4380⟩,⟨⟨Z1193,(R Z7001 u104 104),Z1193,Z1193⟩,(R Z2351 u38 38),Z3188,Z4676⟩⟩,⟨⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5387,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u22 Z1511 22),Z7439,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2647,Z3382⟩,⟨⟨Z685,Z5854,Z685,Z685⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R (R Z7651 u34 34) u88 88) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2810,Z4060⟩,⟨⟨(R u27 Z941 27),(R Z6857 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2169 u98 98) u108 108),(R u57 Z2955 57),Z4460⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7110 u88 88) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2414,Z3233,Z4724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18007 ok18007)
