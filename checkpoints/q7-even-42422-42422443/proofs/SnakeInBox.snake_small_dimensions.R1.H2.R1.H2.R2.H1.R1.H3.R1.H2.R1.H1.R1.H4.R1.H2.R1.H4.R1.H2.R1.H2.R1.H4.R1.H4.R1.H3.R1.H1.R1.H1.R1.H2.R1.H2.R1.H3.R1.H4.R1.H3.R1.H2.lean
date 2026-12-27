import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s39276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 130857722445934) (lf 57349)) (node (lf 18144022470681) (lf 1117002671837872200) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486466157489772093634) (lf 1116998272247857216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 61029808136231) (lf 8191047997842755108872) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 837765197866680366) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 9372081032898448162936) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574827) (lf 1062937482519379982) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7748434236364146507923) (lf 107214061830190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 7084360455804573614104) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 891811142442729492) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 891794098670321684) (lf 16712114389) (lf 16712114389))) (node (node (lf 6789122479188201341064) (lf 1026927928699289640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389140509) (lf 6641584558137745408030) (lf 8389140509) (lf 8389140509)) (node (lf 123710025195679) (lf 999906881429028932) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841377) (lf 8191291205416773091360) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597575) (lf 3260721) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 1144031966183538774) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027399367) (lf 9372026949020989390894) (lf 14027399367) (lf 14027399367)) (node (lf 15504023721) (lf 1062939681140015112) (lf 15504023721) (lf 15504023721))) (node (node (lf 11611119761) (lf 3514795) (lf 11611119761) (lf 11611119761)) (node (lf 11342749833) (lf 900822189719748666) (lf 11342749833) (lf 11342749833)) (node (lf 1513271053890756686) (lf 891787497708085256) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203907735727) (lf 7674737325460087685134) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 107213927677976) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515687) (lf 6862900449926877265948) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 806234503587856410) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 1062937483324686362) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236565) (lf 136352529481848) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 9297996769550045495326) (lf 12953575583) (lf 12953575583)) (node (lf 6510338081) (lf 1071965574978715718) (lf 6510338081) (lf 6510338081)) (node (lf 70926620958785) (lf 7674737337554715590692) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1220741) (lf 3309885) (lf 1220741) (lf 1220741)) (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 745551) (lf 8855446063959214129210) (lf 745551) (lf 745551)) (node (lf 1117024664420122824) (lf 8781587002582412951560) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 113809185431687) (lf 3482023) (lf 113809185431687) (lf 113809185431687)) (node (lf 3154436111) (lf 1008922874427998292) (lf 3154436111) (lf 3154436111)) (node (lf 6107603027) (lf 98415418540040) (lf 6107603027) (lf 6107603027)) (node (lf 16175194321) (lf 6051225691885624573972) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671562903) (lf 878297595318222876) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1008900885000749084) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 936836691409895456) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 7674737332057157451802) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022454295) (lf 900827139937992756) (lf 18144022454295) (lf 18144022454295)) (node (lf 8657575969) (lf 9150395800859894513704) (lf 8657575969) (lf 8657575969)) (node (lf 7181492323) (lf 1071978764487606323) (lf 7181492323) (lf 7181492323)) (node (lf 3293449) (lf 1062958376864497732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 1134992877669023772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173398220994) (lf 9372026958916594040896) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16846282987) (lf 8781316789903305113614) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (node (lf 167133283991592) (lf 6862891440528599253016) (lf 167133283991592) (lf 167133283991592)) (node (lf 14295802005) (lf 129754385727502) (lf 14295802005) (lf 14295802005)) (node (lf 1859795) (lf 7305649324896429572116) (lf 1859795) (lf 1859795))) (node (node (lf 10330428900450345582600) (lf 963877533244899358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 483355) (lf 8855274910680699322396) (lf 483355) (lf 483355)) (node (lf 1567320846086340636) (lf 1112496871106445348) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 16980541676) (lf 7674584212968361459744) (lf 16980541676) (lf 16980541676))) (node (node (lf 105014166282383) (lf 900827140743299136) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042054213) (lf 1026916384095633454) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 639585922467348488) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408153) (lf 936857582734803014) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 53330676293657) (lf 1008922877850550356) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489704943750) (lf 7822230230848925761582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012120989734) (lf 6051252706886319079432) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 110512261111943) (lf 3195229) (lf 110512261111943) (lf 110512261111943)) (node (lf 22542605918217) (lf 1008901983707070510) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 806225706286743560) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324271) (lf 7305649321597894688782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801122323) (lf 109964250185800) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322458773) (lf 9297969744653746339864) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950551) (lf 1112503467102568468) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 936830094944108564) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 1135014319756378152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1423205656265441308) (lf 783720903766032414) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 140202699612375) (lf 135805525327940) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808577) (lf 1062971568588308512) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 873787397950718084) (lf 3424565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 1117015865977405536) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512009) (lf 8486340042399976734772) (lf 13490512009) (lf 13490512009)) (node (lf 16711999657) (lf 7674728314962298044424) (lf 16711999657) (lf 16711999657))) (node (node (lf 94568470151300) (lf 3539301) (lf 94568470151300) (lf 94568470151300)) (node (lf 7181131811) (lf 1080966174814896186) (lf 7181131811) (lf 7181131811)) (node (lf 132506252353737) (lf 936847137911209992) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855513644349823500462) (lf 891790800135438350) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466519) (lf 9150296715071022415900) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 1112503467505221658) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693419988264583224) (lf 7305649328194964455450) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1946378261) (lf 878307492130979886) (lf 1946378261) (lf 1946378261)) (node (lf 17114325179) (lf 783720904437121064) (lf 17114325179) (lf 17114325179)) (node (lf 8657838161) (lf 999913478498795600) (lf 8657838161) (lf 8657838161)) (node (lf 3195139) (lf 891802894763343908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876635) (lf 9150611983537613340730) (lf 876635) (lf 876635)) (node (lf 1117024664419893416) (lf 999873892657643528) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 113811198697607) (lf 3473779) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403384938639) (lf 1035951069262037088) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 806232303759261710) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 8191048004439824875540) (lf 958563) (lf 958563))) (node (node (lf 10671546503) (lf 900827138327379996) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 7822203199355556839452) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967331868826) (lf 129753109913632) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 891797397205205018) (lf 16846119099) (lf 16846119099))) (node (node (lf 18144022421519) (lf 1116999922052169780) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953567392) (lf 8855337967672552390696) (lf 12953567392) (lf 12953567392)) (node (lf 15772442787) (lf 15839158400) (lf 15772442787) (lf 15772442787)) (node (lf 3244303) (lf 1062963874422718532) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 783718703803252776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480325) (lf 8486511190180933402696) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 7231817309306648477710) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936836693155233928) (lf 3441023) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1466419) (lf 9150287705672744402968) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1071955127135223822) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 8781388850795878055956) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 1116999920575774750) (lf 10805780631) (lf 10805780631)) (node (lf 104466155454618) (lf 7822284264148849655836) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034719) (lf 936847139790258212) (lf 53332690034719) (lf 53332690034719)) (node (lf 69827243663455) (lf 738678308409212960) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 122606218076311) (lf 1026927930309902400) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940559313576148996) (lf 1144009974407479342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 7231790284410349322248) (lf 15906676933) (lf 15906676933)) (node (lf 3195163) (lf 1071986466974711878) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 10625756967207516225560) (lf 1117009268907638868) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120453641) (lf 8412553062806469427246) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 8191075019440519381000) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 3342685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 1135002773273673774) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165199) (lf 1112477078017802248) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332567638062) (lf 8781388847497343172622) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801187861) (lf 125357412974692) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 8486340027006813945880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868569) (lf 135805524934676) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 1071986463619268628) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 107214867365946) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592287) (lf 8486313008707584557086) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 936857582130823238) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590897) (lf 129753110544416) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 1080989267981631588) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646789) (lf 7822284277342989189172) (lf 1646789) (lf 1646789)) (node (lf 16175112361) (lf 882780302345797640) (lf 16175112361) (lf 16175112361))) (node (node (lf 112161730035844) (lf 3457383) (lf 112161730035844) (lf 112161730035844)) (node (lf 163834346553378) (lf 1026926277821235264) (lf 163834346553378) (lf 163834346553378)) (node (lf 8855446076609906966728) (lf 999873892053663752) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 936826796409225230) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 1026927927625547800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 6862945485923151052828) (lf 1368215) (lf 1368215)) (node (lf 778331) (lf 806234503990509600) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 8781388854094412939290) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 1026927929101942830) (lf 270365) (lf 270365)) (node (lf 9371810785588751483038) (lf 1008900885806055464) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12987084341976450596896) (lf 129756331696208) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326211) (lf 936838891037130788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 10773132748219717271556) (lf 1080947483117223960) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794253) (lf 8855337980866691924032) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 5682263785514463297550) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837191354318991) (lf 3375481) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 130853629116558) (lf 1135032460087623780) (lf 130853629116558) (lf 130853629116558)) (node (lf 5704933445) (lf 882803942785318926) (lf 5704933445) (lf 5704933445)) (node (lf 2056437) (lf 7231844334202947633172) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 1035935127148740636) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 7896017197248293535772) (lf 16711622837) (lf 16711622837)) (node (lf 8389402709) (lf 1071944679626792992) (lf 8389402709) (lf 8389402709)) (node (lf 8658067573) (lf 936833393478991898) (lf 8658067573) (lf 8658067573))) (node (node (lf 52228882915343) (lf 900827140340645946) (lf 52228882915343) (lf 52228882915343)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 64328208785445) (lf 5903597689503081414664) (lf 64328208785445) (lf 64328208785445)) (node (lf 3490067) (lf 8781650085962545086532) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13356032135) (lf 3260753) (lf 13356032135) (lf 13356032135)) (node (lf 6912548903) (lf 1008898685172187176) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 9298240000213807661152) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 1062934183984447502) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812127763) (lf 3277185) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 6641584554839210524696) (lf 417811) (lf 417811)) (node (lf 12618104422856248573974) (lf 806229005626982420) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131061) (lf 8191237155624174780436) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780629) (lf 878297596123529256) (lf 10805780629) (lf 10805780629)) (node (lf 4362559541) (lf 9298023790048298139676) (lf 4362559541) (lf 4362559541)) (node (lf 69825364451359) (lf 135805525065764) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 1062957274936934432) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218043535) (lf 1135014321366990912) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 1135006073687605300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1062930885046861832) (lf 15369543845) (lf 15369543845)) (node (lf 3326235) (lf 8781650092559614853200) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 1026938375871692886) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512069) (lf 8412580084404233699374) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 7231862342004387381256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767399558) (lf 3318163) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766245) (lf 1080962876280012852) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 882780298319126536) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 8191237152325639897102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371454885892) (lf 138551552508028) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 319511) (lf 9298185917435860516888) (lf 319511) (lf 319511)) (node (lf 14295834777) (lf 98416223846420) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 7231844337501482516506) (lf 974935) (lf 974935))) (node (node (lf 981886983952629915) (lf 123158389948512) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 8264979101420431556638) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 129755661099078) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889525313) (lf 8191237164420267802660) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1122437) (lf 3522871) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624773784) (lf 1080990367493259366) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027399305) (lf 9298276004821570879540) (lf 14027399305) (lf 14027399305)) (node (lf 16712081609) (lf 8781541966586139164680) (lf 16712081609) (lf 16712081609))) (node (node (lf 1216014783430647814) (lf 3285391) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 385063) (lf 1008916277358231624) (lf 385063) (lf 385063)) (node (lf 8855446076609906933904) (lf 135805524836360) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8657969233) (lf 1071986463216615438) (lf 8657969233) (lf 8657969233))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 9150341751067296202780) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 891800695136108576) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 8191237158922709663770) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537361557) (lf 1144021519413788718) (lf 10537361557) (lf 10537361557)) (node (lf 532537) (lf 6862999535715749363752) (lf 532537) (lf 532537)) (node (lf 15101206689) (lf 1112519963803762768) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 129753378979876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 864776900026302492) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925327) (lf 9298167925027583557696) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 7305577264003856629774) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940559) (lf 3473785) (lf 14026940559) (lf 14026940559)) (node (lf 7583686697) (lf 1135039057157390448) (lf 7583686697) (lf 7583686697)) (node (lf 12544308434414017740820) (lf 936847138313863182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 1062937482922033172) (lf 2056439) (lf 2056439))) (node (node (lf 10330320810210796666888) (lf 1144021518205829148) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416524441) (lf 7084387479601361141788) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846489043028) (lf 98417029152800) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 139105000128748) (lf 1071986464021921818) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 105014166282395) (lf 1080971125435793466) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 864786797510000686) (lf 1630403) (lf 1630403)) (node (lf 1603345245796859940) (lf 7674485120582419595272) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3277077) (lf 1071964472044535876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 105564660170816) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 9372081019704308629600) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368015970476) (lf 7231844330904412749838) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403094675) (lf 107212988088350) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 810742501127651352) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 738671710735466516) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 7674737328758622568468) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715631349897) (lf 900827139132686376) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389091381) (lf 9298185919634883772444) (lf 8389091381) (lf 8389091381)) (node (lf 105785658228184424664121374) (lf 98417297588260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1148553160883421374) (lf 8191246169420499304480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104918) (lf 1008916280780783688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848834) (lf 900825490133680192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134705543946405) (lf 6051225685288554807304) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211553) (lf 1071971069114302544) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 35736342749209) (lf 1135017070347386952) (lf 35736342749209) (lf 35736342749209)) (node (lf 7896134315035445444742) (lf 1135012670757371968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012121219142) (lf 1062934183581794312) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9740205152083657170950) (lf 3490135) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8486285992611741450374) (lf 864786795630952494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 15839158391) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 8781370833098833657870) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 107214464483380) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 7896017195049270280216) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 891794098066341908) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 8191291198819703324692) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1035935127954047016) (lf 1269787) (lf 1269787)) (node (lf 8389042205) (lf 6862945487022662680606) (lf 8389042205) (lf 8389042205)) (node (lf 140202833862871) (lf 129755525972019) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841345) (lf 1062963872006799392) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 1026943873429831776) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912455614601) (lf 7379535397975390371892) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081639) (lf 8781388844198808289288) (lf 16712081639) (lf 16712081639))) (node (node (lf 13758603409) (lf 3375461) (lf 13758603409) (lf 13758603409)) (node (lf 12416524425) (lf 954865385248292922) (lf 12416524425) (lf 12416524425)) (node (lf 1513271053890756680) (lf 891811141637423112) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 8191246159524894654478) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339658901) (lf 878297595049787416) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 7084261378811794538524) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 882803943590625306) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 8781370839695903424538) (lf 2039929) (lf 2039929))) (node (node (lf 2214830107) (lf 138551552737404) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 7379562407478526738462) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 108863664685126) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926084087873) (lf 8191246171619522560036) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1351813) (lf 3326269) (lf 1351813) (lf 1351813)) (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 876623) (lf 9150593969139103825978) (lf 876623) (lf 876623)) (node (lf 1117024664420122792) (lf 936823497874341896) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (node (lf 7449600047) (lf 1135023663994601556) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 806225706689396750) (lf 5704933395) (lf 5704933395)) (node (lf 16175177937) (lf 7231817312605183361044) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893319) (lf 878300893853155356) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 6641611578635998052380) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 1112503467907874848) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 8191246166121964421146) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022454287) (lf 954870335466537012) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115624272032) (lf 7084387486198430908456) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504023779) (lf 130857722298419) (lf 15504023779) (lf 15504023779)) (node (lf 3326217) (lf 8781541999571487998020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 783713206245113886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027432133) (lf 9298276011418640646208) (lf 14027432133) (lf 14027432133)) (node (lf 1126030764565946594) (lf 666610818766503950) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 167133284139054) (lf 7084252369413516525592) (lf 167133284139054) (lf 167133284139054)) (node (lf 16443416725) (lf 129751902511118) (lf 16443416725) (lf 16443416725)) (node (lf 1859763) (lf 7674584206371291693076) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 1008913529518686238) (lf 84122774184073) (lf 84122774184073)) (node (lf 8254873627) (lf 9150422815860589019164) (lf 8254873627) (lf 8254873627)) (node (lf 1567320846488993820) (lf 891811143516471332) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 2089087) (lf 8191093047033168429088) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326799) (lf 954870336271843392) (lf 122606352326799) (lf 122606352326799)) (node (lf 55531042021381) (lf 1080959579624177710) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497681061) (lf 5682263782215928414216) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490073) (lf 1062971571138445382) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 10625612834976808796184) (lf 1026937276360065108) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1646665) (lf 8486313017503677579310) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 7231844327605877866504) (lf 16040911075) (lf 16040911075))) (node (node (lf 110510650499205) (lf 3244381) (lf 110510650499205) (lf 110510650499205)) (node (lf 2751782921) (lf 1035923581471342638) (lf 2751782921) (lf 2751782921)) (node (lf 14027448463) (lf 666607519627640840) (lf 14027448463) (lf 14027448463)) (node (lf 69826438291503) (lf 7674584203072756809742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004497941) (lf 116561319952468) (lf 29139004497941) (lf 29139004497941)) (node (lf 828761849185206420) (lf 7896044216647034552344) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101255833) (lf 999897533499818004) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 1062971567783002132) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426366930962) (lf 1144021519011135528) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1423205656265392156) (lf 864785697058848798) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 140202699612319) (lf 1071964470836232243) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023743073) (lf 8781650066171335786528) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 1135030264486920288) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399365) (lf 9150422829054728552500) (lf 14027399365) (lf 14027399365)) (node (lf 15503794345) (lf 8191237149027105013768) (lf 15503794345) (lf 15503794345))) (node (node (lf 112160656195716) (lf 3359079) (lf 112160656195716) (lf 112160656195716)) (node (lf 163831125229602) (lf 1135009370343440442) (lf 163831125229602) (lf 163831125229602)) (node (lf 123709085524113) (lf 1112503466297262088) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762365821102) (lf 8191291195521168441358) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822122132367603810436) (lf 900827138058944536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564839) (lf 9297870667660967264284) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 129754385825818) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1693423836756623416) (lf 7674584209669826576410) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 237595) (lf 900827139535339566) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 810742502201393192) (lf 12819226783) (lf 12819226783)) (node (lf 6510223393) (lf 999913474472263760) (lf 6510223393) (lf 6510223393)) (node (lf 3227907) (lf 8191291207615796346916) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 1486246157188972610) (lf 9150620990736868098106) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1117024664285675688) (lf 1071986462813962248) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 783713206245908614) (lf 3506547) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 1080987065535823968) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 738668407637180430) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1062934184387100692) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 954870333855924252) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 8486285986010308657180) (lf 12953526453) (lf 12953526453)) (node (lf 6510305365) (lf 129754385874976) (lf 6510305365) (lf 6510305365)) (node (lf 9372081034554964132026) (lf 8191291202118238208026) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636831121423) (lf 1135014320561684532) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115624272032) (lf 8855446054063609479208) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 130853897240686) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260687) (lf 8781587035567761784900) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 810740301567524904) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679557) (lf 8855446071655795523656) (lf 1679557) (lf 1679557)) (node (lf 132507057823917) (lf 7305604285601620901902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 9297861658262689251352) (lf 434227) (lf 434227)) (node (lf 12618104422856248672326) (lf 1071934784626606094) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389599349) (lf 738671711339446292) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893321) (lf 1135014319085289502) (lf 10268893321) (lf 10268893321)) (node (lf 137451705688242) (lf 8265006121918684200988) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825498701911) (lf 129753378349092) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 7305793446681575456800) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031887) (lf 1035935129564659776) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940565910645915652) (lf 837768498280611892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 7305577260705321746440) (lf 15906676901) (lf 15906676901)) (node (lf 3244315) (lf 129755660681286) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10625756967207516209176) (lf 1135023667417153620) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 44535120437257) (lf 9150422825756193669166) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1062937482116726792) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 3162463) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541129) (lf 1144009972528431150) (lf 3825541129) (lf 3825541129)) (node (lf 16040845519) (lf 738665109102297096) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 738668412804562958) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83417800140907063963435012) (lf 126456924602470) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 9150422813661565763608) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101239497) (lf 1071938082557026324) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 129752305238036) (lf 991351) (lf 991351))) (node (node (lf 120407194837147) (lf 107215270019136) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523358271) (lf 9150395795362336374814) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 1112503470458011718) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590881) (lf 1071944680835235872) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 1117018065000661092) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495625) (lf 9298023803242437673012) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 7674737322161552801800) (lf 16711983305) (lf 16711983305))) (node (node (lf 1171471) (lf 3506535) (lf 1171471) (lf 1171471)) (node (lf 15906218149) (lf 1080969473349779520) (lf 15906218149) (lf 15906218149)) (node (lf 8265082710607389065360) (lf 129751499300872) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 70926084202577) (lf 1062971567380348942) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822230220957885309060) (lf 1080971123154092056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 7084306414808068325404) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 745555) (lf 882803943993278496) (lf 745555) (lf 745555)) (node (lf 8523849851) (lf 738675009874329626) (lf 8523849851) (lf 8523849851))) (node (node (lf 237589) (lf 1080971124630487086) (lf 237589) (lf 237589)) (node (lf 1581121) (lf 6641611585233067819048) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 135805525426256) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 1062971568856743972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 1134990678645768216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925325) (lf 8855392024062220468288) (lf 1925325) (lf 1925325)) (node (lf 909419) (lf 5903624714399380570126) (lf 909419) (lf 909419))) (node (node (lf 927837191354310790) (lf 3408249) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130854635823246) (lf 1080990364070707302) (lf 130854635823246) (lf 130854635823246)) (node (lf 5704933397) (lf 891811142040076302) (lf 5704933397) (lf 5704933397)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 1080971123422527516) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526441) (lf 8412526031313100505116) (lf 12953526441) (lf 12953526441)) (node (lf 6510256157) (lf 1071955128343183392) (lf 6510256157) (lf 6510256157)) (node (lf 1056893) (lf 1062971568185655322) (lf 1056893) (lf 1056893))) (node (node (lf 52231030431759) (lf 954870335869190202) (lf 52231030431759) (lf 52231030431759)) (node (lf 581699) (lf 9372026945722454507560) (lf 581699) (lf 581699)) (node (lf 1603345245797105732) (lf 6051171642093026263048) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3178773) (lf 999906878006476868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912598055) (lf 1080956279210246184) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 9372026976508780085344) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167116) (lf 8781343811501069385742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570256915) (lf 3309953) (lf 5570256915) (lf 5570256915)) (node (lf 1482931) (lf 6862945483724127797272) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 806232304161914900) (lf 14967038163) (lf 14967038163)) (node (lf 8389566565) (lf 1062957274131628052) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094446217) (lf 878300894658461736) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362559517) (lf 8855337961075482624028) (lf 4362559517) (lf 4362559517)) (node (lf 69825364418591) (lf 1071946878650048548) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148555360443678942) (lf 8781532972581023940640) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172895966150788) (lf 864793394579767354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081079493) (lf 8781316786604770230280) (lf 134706081079493) (lf 134706081079493)) (node (lf 3440927) (lf 999913475076243536) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 1080981571400237142) (lf 88521357598865) (lf 88521357598865)) (node (lf 13490512069) (lf 8855301942174068244526) (lf 13490512069) (lf 13490512069)) (node (lf 16175128805) (lf 7305649318299359805448) (lf 16175128805) (lf 16175128805))) (node (node (lf 7379454317793767399556) (lf 3342687) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766217) (lf 1135006071808557108) (lf 11342766217) (lf 11342766217)) (node (lf 12396716473473078771784) (lf 882803942382665736) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735783) (lf 1062957273728974862) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371656237060) (lf 139651064135806) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123072213014) (lf 6198817663272125448220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 720660606197432346) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 7305631313796454940698) (lf 2040055) (lf 2040055))) (node (node (lf 981886983818403986) (lf 125357413204068) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 8412553054010376405022) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 129755660607558) (lf 1843297) (lf 1843297)) (node (lf 70926889394241) (lf 1062957275205369892) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 1117019164512288870) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027399305) (lf 8855301948771138011194) (lf 14027399305) (lf 14027399305)) (node (lf 16712081577) (lf 891787501600555016) (lf 16712081577) (lf 16712081577))) (node (node (lf 1216014783430770703) (lf 3309935) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 516143) (lf 1080973871396290632) (lf 516143) (lf 516143)) (node (lf 8855446076609772716176) (lf 1071931485487259656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657395039200723024) (lf 129751902584846) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5838675991) (lf 878288799225069596) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 810742501396086812) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 1112497970349654048) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 1062957274534281242) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813397) (lf 837768491234181172) (lf 10805813397) (lf 10805813397)) (node (lf 532513) (lf 7084360464600666636328) (lf 532513) (lf 532513)) (node (lf 123709957996704) (lf 114361222824016) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211529) (lf 1071946879858491428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 125905692598437) (lf 900805697045331996) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794243) (lf 9371954901322555981888) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 7674512145478718750734) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520417992841) (lf 3506553) (lf 88520417992841) (lf 88520417992841)) (node (lf 7583834159) (lf 1135043455203901560) (lf 7583834159) (lf 7583834159)) (node (lf 14295916741) (lf 936826795805245454) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 8781370836397368541204) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345598996) (lf 878294296917508126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622825) (lf 8264979100320919928860) (lf 16711622825) (lf 16711622825)) (node (lf 1567305452923551772) (lf 87969521131552) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16980590836) (lf 129752707891226) (lf 16980590836) (lf 16980590836))) (node (node (lf 122606352326811) (lf 1116999922454822970) (lf 122606352326811) (lf 122606352326811)) (node (lf 1728707) (lf 900815594529030190) (lf 1728707) (lf 1728707)) (node (lf 15906676963) (lf 8190993954647226564616) (lf 15906676963) (lf 15906676963)) (node (lf 3293461) (lf 8191291226307494019142) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 123156846215264) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 9298276037806919712880) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 7305631307199385174030) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 107213659177000) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 864785696656195608) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 1112479277846396948) (lf 14430036119) (lf 14430036119)) (node (lf 7852433461) (lf 8191246162823429537812) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780617) (lf 954870334661230632) (lf 10805780617) (lf 10805780617)) (node (lf 8389091357) (lf 9150620974244193681436) (lf 8389091357) (lf 8389091357)) (node (lf 105785658228184424395685918) (lf 891820490371940420) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9408965512754617893054) (lf 1062958374448578592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104910) (lf 1026930679290298440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98530627489893313900199942) (lf 954868685662224448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 7231817306008113594376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 1071986468585324638) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 53328528793625) (lf 1144024269602144328) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486430125394151096454) (lf 1080973873275338824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 8781343808202534502408) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9740205152083657170948) (lf 3539287) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1384489) (lf 900815592649981998) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 806222407751811080) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897071) (lf 720654014295048206) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029715) (lf 107214867136570) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025317) (lf 8412526029114077249560) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150809) (lf 936830091722645524) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 1062963871201493012) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 1080971124227833896) (lf 32437673631771) (lf 32437673631771)) (node (lf 1423172670513905692) (lf 7084306415907579953182) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 123710025162911) (lf 129755526881348) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808625) (lf 8781587015776552484896) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 1035951072684589152) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646791) (lf 8264979113515059462196) (lf 1646791) (lf 1646791)) (node (lf 16175128777) (lf 738665114269679624) (lf 16175128777) (lf 16175128777))) (node (node (lf 13758734481) (lf 3391845) (lf 13758734481) (lf 13758734481)) (node (lf 828755251310133384) (lf 1008908580776837178) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 132505178595473) (lf 891787500996575240) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 1062958373240619022) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136316053) (lf 878300893584719896) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 8412426952121298173980) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 891811142845382682) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693423836756623476) (lf 720660611364814874) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 2214830107) (lf 139651064365182) (lf 2214830107) (lf 2214830107)) (node (lf 12819325103) (lf 8265006123018195828766) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 135802974634054) (lf 53332689952801) (lf 53332689952801)) (node (lf 116061638510497148122693696) (lf 1062958374717014052) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 11208532131) (lf 1144046259834699888) (lf 11208532131) (lf 11208532131)) (node (lf 745539) (lf 9298167921729048674362) (lf 745539) (lf 745539)) (node (lf 1080990369708572840) (lf 1062971566977695752) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449468943) (lf 1008923973939626070) (lf 7449468943) (lf 7449468943)) (node (lf 102157552558725185994768402) (lf 1112470481350590478) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507124990160) (lf 7305604288900155785236) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 999897534305124384) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 1062958374045925402) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636831121435) (lf 1026927929504596020) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953567416) (lf 8486340035802906968104) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 130857722863726) (lf 15369789603) (lf 15369789603)) (node (lf 3162383) (lf 891820486949388356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 864777999537930270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513101) (lf 9372062987713613070400) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873125) (lf 5903651735997144842254) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (node (lf 1369155863667130408) (lf 8412417942723020161048) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1098995421161226388) (lf 135805524885518) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 1026927928028200990) (lf 10268893333) (lf 10268893333)) (node (lf 4228341787) (lf 9297996768450533867548) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 1112497970618089508) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 1062939682750627872) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122608365609119) (lf 963877535526600768) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940565910847266882) (lf 1116988376643207214) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 125909316706469) (lf 5903624711100845686792) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522841) (lf 8781650087062056714310) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3375401) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 1035944475614822484) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120453701) (lf 9297969756748374245422) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007367) (lf 7305631303900850290696) (lf 15504007367) (lf 15504007367))) (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541157) (lf 1080959577745129518) (lf 3825541157) (lf 3825541157)) (node (lf 14966972615) (lf 806229004821676040) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567834702) (lf 8191093037137563779086) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46731190542357) (lf 117660831580246) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 8264979098121896673304) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711868617) (lf 1112511163684077588) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 8781650059574266019860) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501148690) (lf 107214062059566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564735) (lf 6862999530218191224862) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 1071964475467087940) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023743041) (lf 999887086797176864) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 1144037463741677664) (lf 106113677861009) (lf 106113677861009)) (node (lf 14027399365) (lf 9297996781644673400884) (lf 14027399365) (lf 14027399365)) (node (lf 16712081637) (lf 1062957273326321672) (lf 16712081637) (lf 16712081637))) (node (node (lf 112161729937540) (lf 3408231) (lf 112161729937540) (lf 112161729937540)) (node (lf 163834346455074) (lf 900825488254632000) (lf 163834346455074) (lf 163834346455074)) (node (lf 132505178546321) (lf 999873890375589896) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762097385646) (lf 1062963870798839822) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564823) (lf 6420223628153316507676) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 135805524983834) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2040053) (lf 8191093043734633545754) (lf 2040053) (lf 2040053))) (node (node (lf 2214830101) (lf 954870335063883822) (lf 2214830101) (lf 2214830101)) (node (lf 17114325167) (lf 837764099965665320) (lf 17114325167) (lf 17114325167)) (node (lf 8657838113) (lf 129756331376691) (lf 8657838113) (lf 8657838113)) (node (lf 3260675) (lf 1062963872275234852) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 55528088969251) (lf 864774701003046936) (lf 55528088969251) (lf 55528088969251)) (node (lf 1695949) (lf 9298194943326812946490) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 129751499931656) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 3539315) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 104465350049934) (lf 1135030261064368224) (lf 104465350049934) (lf 104465350049934)) (node (lf 8043744303020015894674) (lf 806234502782550030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 8781343814799604269076) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 1008913529384468508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 8389402715) (lf 129753110470688) (lf 8389402715) (lf 8389402715)) (node (lf 2072701) (lf 1062963871604146202) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165839) (lf 1144021519816441908) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953518240) (lf 9371954888128416448552) (lf 12953518240) (lf 12953518240)) (node (lf 1876069) (lf 5460875831733246869512) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 936856483223175236) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 837761899331797032) (lf 1368103) (lf 1368103)) (node (lf 1941709) (lf 8855464099248444571744) (lf 1941709) (lf 1941709)) (node (lf 139104396091565) (lf 7674539167076483022862) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 3178881) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 6862900447727854010392) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 1112519959374577678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131109) (lf 7305793440084505690132) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520954912905) (lf 1144021518340046878) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 8412580074508629049372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 129754385907748) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457101795695841518534718) (lf 7674728328156437577760) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606218076303) (lf 1080971125838446656) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670172896167502018) (lf 864790096044884020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 1071965571556163654) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 88521357631633) (lf 1144030866671910996) (lf 88521357631633) (lf 88521357631633)) (node (lf 1477220814650114056) (lf 7379562416274619760686) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407143526599) (lf 8781370829800298774536) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454313395251101828) (lf 3211615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724715757726105608) (lf 837768496401563700) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14966972559) (lf 806234502379896840) (lf 14966972559) (lf 14966972559)) (node (lf 110621361574202983892762670) (lf 7305793436785970806798) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980732527781374738436) (lf 131954482741360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466967) (lf 9297996766251510611992) (lf 466967) (lf 466967)) (node (lf 16711950549) (lf 1071938083161489428) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 1071938083765469204) (lf 1040503) (lf 1040503))) (node (node (lf 837756402579759250) (lf 109964250415176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341791) (lf 9297969747952281223198) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 999907976914124870) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590849) (lf 7305793448880598712356) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630683653) (lf 3473719) (lf 4630683653) (lf 4630683653)) (node (lf 7084274890716363292816) (lf 1135032463510175844) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13490495625) (lf 8855446060660679245876) (lf 13490495625) (lf 13490495625)) (node (lf 16711983273) (lf 8191246156226359771144) (lf 16711983273) (lf 16711983273))) (node (node (lf 1215997190170861574) (lf 3539303) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15839109284) (lf 1135012668878323776) (lf 15839109284) (lf 15839109284)) (node (lf 8855378520966094717072) (lf 129754385678344) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8657969263) (lf 8781650056275731136526) (lf 8657969263) (lf 8657969263))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7379454319987958022172) (lf 1515577) (lf 1515577)) (node (lf 1007707) (lf 891800691847618592) (lf 1007707) (lf 1007707)) (node (lf 8389615723) (lf 7305793443383040573466) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521223397525) (lf 1116999921649516590) (lf 88521223397525) (lf 88521223397525)) (node (lf 532543) (lf 6862972514117985091624) (lf 532543) (lf 532543)) (node (lf 15101321377) (lf 1071971067906097203) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 8781650068370359042084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 810733704497758236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695939) (lf 8855446067257749012544) (lf 1695939) (lf 1695939)) (node (lf 876643) (lf 6051198666989325418510) (lf 876643) (lf 876643))) (node (node (lf 9731956873) (lf 3424633) (lf 9731956873) (lf 9731956873)) (node (lf 1071961176664227982) (lf 1135033559599251558) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 1112497969141694478) (lf 7852433477) (lf 7852433477)) (node (lf 2007251) (lf 7674566191972782178324) (lf 2007251) (lf 2007251))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 8486313007608072929308) (lf 12953526425) (lf 12953526425)) (node (lf 8389402653) (lf 1112519960582537248) (lf 8389402653) (lf 8389402653)) (node (lf 1024117) (lf 8781650062872800903194) (lf 1024117) (lf 1024117))) (node (node (lf 86441664369572614550798358) (lf 1008913531397734458) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 680003) (lf 810743601981456430) (lf 680003) (lf 680003)) (node (lf 1603345245797105700) (lf 7231763262812585050120) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3195157) (lf 1071986466840494148) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 1144006673993547816) (lf 11745435815) (lf 11745435815)) (node (lf 7449747535) (lf 9298276029010826690656) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167084) (lf 693632416530776078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82814444134824463330082835) (lf 107212585435160) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1532083) (lf 7084306412609045069848) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 738671706172063764) (lf 14430134471) (lf 14430134471)) (node (lf 8389566549) (lf 8781532965983954173972) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268876937) (lf 878304193193394216) (lf 10268876937) (lf 10268876937)) (node (lf 8389140539) (lf 9298113862040845713436) (lf 8389140539) (lf 8389140539)) (node (lf 105785658228184424664186958) (lf 1071955128611618852) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1148555360443678910) (lf 882793496485330976) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7010483411371519295630) (lf 954873085252239432) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 1008908582655885370) (lf 1630279) (lf 1630279)) (node (lf 134706081079461) (lf 666607520231620616) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490079) (lf 1071986467645800528) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 106113677910161) (lf 1117010368419266646) (lf 106113677910161) (lf 106113677910161)) (node (lf 110514274869385) (lf 8412670156396781273134) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711999717) (lf 7674584199774221926408) (lf 16711999717) (lf 16711999717))) (node (node (lf 10537279621) (lf 3375457) (lf 10537279621) (lf 10537279621)) (node (lf 101716168319113) (lf 1144013271063314484) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076936) (lf 882780301741817864) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058031) (lf 8781532962685419290638) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515699) (lf 6420178592157042720796) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 806232304564568090) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 7674566195271317061658) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952621714) (lf 126456924831846) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575611) (lf 8486340030305348829214) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 135805525344326) (lf 6510338129) (lf 6510338129)) (node (lf 70926621089889) (lf 8781532974780047196196) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 1135033563021803622) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646729) (lf 9150485882748046737466) (lf 1646729) (lf 1646729)) (node (lf 16174882985) (lf 8191291192222633558024) (lf 16174882985) (lf 16174882985))) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (node (lf 385039) (lf 1117002668415320136) (lf 385039) (lf 385039)) (node (lf 1728595) (lf 1071955126732570632) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 1071934785230585870) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659603) (lf 878294296783290396) (lf 5838659603) (lf 5838659603)) (node (lf 8120639541) (lf 837764099160358940) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 936836688792412192) (lf 8255135771) (lf 8255135771)) (node (lf 16980599003) (lf 8781532969282489057306) (lf 16980599003) (lf 16980599003))) (node (node (lf 87971467575444) (lf 878304193998700596) (lf 87971467575444) (lf 87971467575444)) (node (lf 1056833) (lf 8486313014205142695976) (lf 1056833) (lf 1056833)) (node (lf 6913040483) (lf 129757271711838) (lf 6913040483) (lf 6913040483)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 125906229469349) (lf 954848892573876252) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925315) (lf 9150666030031676768320) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 8191020979543525720078) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 3539321) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583834153) (lf 6198808653873847435288) (lf 7583834153) (lf 7583834153)) (node (lf 14295916693) (lf 999897533097164814) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 720657312829931540) (lf 2056403) (lf 2056403))) (node (node (lf 10330428896601853558792) (lf 878307491057238046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 8412553052910864777244) (lf 1531963) (lf 1531963)) (node (lf 12839492374438240485404) (lf 135800424497184) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 16980590828) (lf 7231862355198526914592) (lf 16980590828) (lf 16980590828))) (node (node (lf 88521357582479) (lf 1135014320964337722) (lf 88521357582479) (lf 88521357582479)) (node (lf 1859779) (lf 954858790057574446) (lf 1859779) (lf 1859779)) (node (lf 15369789637) (lf 1062927586511929352) (lf 15369789637) (lf 15369789637)) (node (lf 3326229) (lf 1062963874556936262) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 138550009004156) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 9372063014101892137072) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007367613317292) (lf 7674566188674247294990) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403111059) (lf 13087637648) (lf 10403111059) (lf 10403111059)) (node (lf 3825639461) (lf 6862972505321892069400) (lf 3825639461) (lf 3825639461)) (node (lf 9076798001593970114710) (lf 882803943187972116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1062958373643272212) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 963877533915988008) (lf 12416458905) (lf 12416458905)) (node (lf 4362510365) (lf 9298194926834138529820) (lf 4362510365) (lf 4362510365)) (node (lf 123710025195735) (lf 936856486645727300) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023841401) (lf 8781541979780278698016) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140627843072142) (lf 1035937878545055816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 1008911881190768704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7305604282303086018568) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 129757271294046) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 963886881576763476) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400238163494748198) (lf 693629117995892744) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 110510650499207) (lf 3178845) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782949) (lf 963865987433283630) (lf 2751782949) (lf 2751782949)) (node (lf 14966989007) (lf 666607515064238088) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574767) (lf 7231862345302922264590) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46730922074131) (lf 107215269789760) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702591025301) (lf 8486313005409049673752) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255881) (lf 936847138716516372) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 8781587009179482718228) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368998033204142098) (lf 1116999921246863400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1423205656265441332) (lf 8855193846986918133790) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 140202833862815) (lf 129755526389828) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 936836692013875232) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 1080987068958376032) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512009) (lf 8412553066105004310580) (lf 13490512009) (lf 13490512009)) (node (lf 16175128745) (lf 7305793433487435923464) (lf 16175128745) (lf 16175128745))) (node (node (lf 13758734493) (lf 3457381) (lf 13758734493) (lf 13758734493)) (node (lf 7181131823) (lf 1026922979286351930) (lf 7181131823) (lf 7181131823)) (node (lf 132505178579089) (lf 1112497968739041288) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017710) (lf 8781541969884674048014) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 878304192119652376) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466535) (lf 8486213928416270598172) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 936847139119169562) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515448) (lf 7231862351899992031258) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378261) (lf 878300895061114926) (lf 1946378261) (lf 1946378261)) (node (lf 12819325087) (lf 9298023791147809767454) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329633) (lf 999913472794427443) (lf 70925010329633) (lf 70925010329633)) (node (lf 3162371) (lf 8781541981979301953572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 876611) (lf 8486529196882861523002) (lf 876611) (lf 876611)) (node (lf 1117019166727536808) (lf 8781650052977196253192) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 96217938911367) (lf 3424627) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468943) (lf 1080981567977685078) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 806229005224329230) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 7674539170375017906196) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 878307490923020316) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 7084333436405832597532) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 1112511164489383968) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 8781541976481743814682) (lf 16846250171) (lf 16846250171))) (node (node (lf 52229017165851) (lf 1080971125033140276) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115624272032) (lf 9150422822457658785832) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 135805659873390) (lf 15504007331) (lf 15504007331)) (node (lf 3211535) (lf 8191291225207982391364) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 1008893187614048286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712333) (lf 9372081002112122585152) (lf 1712333) (lf 1712333)) (node (lf 132507057873069) (lf 6051225688587089690638) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114909770817673) (lf 3383707) (lf 114909770817673) (lf 114909770817673)) (node (lf 167133284139048) (lf 8486204919017992585240) (lf 167133284139048) (lf 167133284139048)) (node (lf 1761367) (lf 1071934784022142990) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1062939681945321492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929289) (lf 1080971123556745246) (lf 88520954929289) (lf 88520954929289)) (node (lf 8254873627) (lf 7379562406379015110684) (lf 8254873627) (lf 8254873627)) (node (lf 69825498701915) (lf 936838887815667748) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023595583) (lf 8781388857392947822624) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 87421577519247) (lf 1008913531800387648) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953868501719538221060) (lf 1135002775152721966) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443613413) (lf 6051198663690790535176) (lf 16443613413) (lf 16443613413)) (node (lf 3162395) (lf 999907977518104646) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 10625756967207516225564) (lf 1080980471888609364) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 40136939708425) (lf 7084387489496965791790) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7674566185375712411656) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 3293533) (lf 110512261177481) (lf 110512261177481)) (node (lf 2751766537) (lf 1116988374764159022) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 806232303356608520) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 1062939681542668302) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801155093) (lf 123158389719136) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 8412553050711841521688) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430052505) (lf 129754385776660) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 999880489727410196) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421711769747) (lf 107214464712756) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592315) (lf 8412526032412612132894) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 936857586157355078) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023611969) (lf 1071986464424575008) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 1035953271707844708) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 7379562419573154644020) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175112393) (lf 8781532959386884407304) (lf 16175112393) (lf 16175112393))) (node (node (lf 112161730035856) (lf 3424615) (lf 112161730035856) (lf 112161730035856)) (node (lf 163834346553390) (lf 1008911879311720512) (lf 163834346553390) (lf 163834346553390)) (node (lf 132506252353681) (lf 999897532694511624) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372022478413690945710) (lf 8781587005880947834894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023615) (lf 6641584557038233780252) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 1071941381091909658) (lf 1794139) (lf 1794139)) (node (lf 2039993) (lf 1062939682347974682) (lf 2039993) (lf 2039993))) (node (node (lf 2214830101) (lf 1008913530592428078) (lf 2214830101) (lf 2214830101)) (node (lf 17114325151) (lf 864785697729937448) (lf 17114325151) (lf 17114325151)) (node (lf 70925010214945) (lf 129756332187728) (lf 70925010214945) (lf 70925010214945)) (node (lf 3318163) (lf 8781587017975575740452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 55528894308389) (lf 900803498022076440) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679555) (lf 9298276008120105762874) (lf 1679555) (lf 1679555)) (node (lf 7449960547) (lf 1071931486695702536) (lf 7449960547) (lf 7449960547))) (node (node (lf 927837190414786694) (lf 3252619) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 130854635823270) (lf 1144037460319125600) (lf 130854635823270) (lf 130854635823270)) (node (lf 1744981) (lf 738668412200583182) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 693635715065659412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 8389353557) (lf 135805525032992) (lf 8389353557) (lf 8389353557)) (node (lf 1024123) (lf 8781587012478017601562) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870927) (lf 878307492936286266) (lf 34636696870927) (lf 34636696870927)) (node (lf 1597507) (lf 9150666016837537234984) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 5682236760618164142088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326223) (lf 1062971571004227652) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 3154452519) (lf 864783497096069160) (lf 3154452519) (lf 3154452519)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 8191048001141289992206) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570207763) (lf 3211649) (lf 5570207763) (lf 5570207763)) (node (lf 417827) (lf 774711505085333528) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 98415821193230) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 7674728321559367811092) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715631349909) (lf 107213927809064) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451504287898) (lf 8855301932278463594524) (lf 137451504287898) (lf 137451504287898)) (node (lf 69825498701855) (lf 129753378906148) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824415) (lf 8191237162221244547104) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592731) (lf 1116999922857476160) (lf 122608365592731) (lf 122608365592731)) (node (lf 7822338331541218279556) (lf 1080962878159061044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 8191020976244990836744) (lf 16443547813) (lf 16443547813)) (node (lf 3293467) (lf 1062971571809534032) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 1008923977362178134) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455614661) (lf 7822284274044454305838) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 720650715760164872) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793297612932) (lf 3277151) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 864790094165835828) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 738665113665699848) (lf 16040714383) (lf 16040714383)) (node (lf 132507192090855) (lf 7674728318260832927758) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980840616371656237074) (lf 136352529252472) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516119) (lf 7822284261949826400280) (lf 516119) (lf 516119)) (node (lf 15101239449) (lf 1112519959777230868) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 6051252716781923729434) (lf 974951) (lf 974951))) (node (node (lf 981871590655615122) (lf 116561320181844) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341883) (lf 7084387480700872769566) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 129755660206131) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889525345) (lf 7674728330355460833316) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 4630814725) (lf 4630814725)) (node (lf 8264866511433774596240) (lf 1144039662764933220) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1712329) (lf 9150620987438333214772) (lf 1712329) (lf 1712329)) (node (lf 15369576617) (lf 1062958372837965832) (lf 15369576617) (lf 15369576617))) (node (node (lf 1216014782356905990) (lf 3211631) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1433647) (lf 963880281084444744) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 129751499857928) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211025) (lf 999877191192526862) (lf 7584211025) (lf 7584211025))) (node (node (lf 1677910035) (lf 1135014318682636312) (lf 1677910035) (lf 1677910035)) (node (lf 4362543157) (lf 8486258964412544385052) (lf 4362543157) (lf 4362543157)) (node (lf 745499) (lf 891811143248035872) (lf 745499) (lf 745499)) (node (lf 8523833435) (lf 7674728324857902694426) (lf 8523833435) (lf 8523833435))) (node (node (lf 10805813403) (lf 1135014320159031342) (lf 10805813403) (lf 10805813403)) (node (lf 4362592289) (lf 7084333443002902364200) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 1071971072536854608) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 1071986464693010468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499043) (lf 837755302262030364) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794255) (lf 9150593972437638709312) (lf 1794255) (lf 1794255)) (node (lf 1007723) (lf 7231790287708884205582) (lf 1007723) (lf 1007723))) (node (node (lf 10805715087) (lf 3449251) (lf 10805715087) (lf 10805715087)) (node (lf 4362461225) (lf 1117024658647875696) (lf 4362461225) (lf 4362461225)) (node (lf 5704818709) (lf 936826793187762190) (lf 5704818709) (lf 5704818709)) (node (lf 2007219) (lf 8191075026037589147668) (lf 2007219) (lf 2007219))) (node (node (lf 31338296188937) (lf 1135014318951071772) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711688377) (lf 9150395794262824747036) (lf 16711688377) (lf 16711688377)) (node (lf 8389304349) (lf 87969520574496) (lf 8389304349) (lf 8389304349)) (node (lf 139105000128748) (lf 999883788262293530) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88521357615247) (lf 1026927929907249210) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 837765199745728558) (lf 1614019) (lf 1614019)) (node (lf 1603336999258325028) (lf 7305550239107557474312) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227925) (lf 129755526463556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 22541666164743) (lf 3227987) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503532199) (lf 95669055520814) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 9372063005305799114848) (lf 5436465167) (lf 5436465167)) (node (lf 8855504637150434525356) (lf 6051252710184853962766) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 107212853870620) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 783720903363379224) (lf 1466531) (lf 1466531)) (node (lf 14967038151) (lf 806234503185203220) (lf 14967038151) (lf 14967038151)) (node (lf 7852564565) (lf 882786899415564308) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 878307491728326696) (lf 12416393365) (lf 12416393365)) (node (lf 3959857181) (lf 9150611967044938924060) (lf 3959857181) (lf 3959857181)) (node (lf 105784551419033653416149022) (lf 1071946879254511652) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1148555360443547838) (lf 7674737335355692335136) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191075032088930599054) (lf 963880284506996808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 56630687899719) (lf 1135009372222488634) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 5903651732698609958920) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178785) (lf 129756331769936) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 1135024766928781398) (lf 123705863954577) (lf 123705863954577)) (node (lf 14027399367) (lf 9298185929530488422446) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 8191093033839028895752) (lf 15504023753) (lf 15504023753))) (node (node (lf 11611021445) (lf 3440993) (lf 11611021445) (lf 11611021445)) (node (lf 12416524453) (lf 864793392700719162) (lf 12416524453) (lf 12416524453)) (node (lf 1513271052884099144) (lf 1112496869227397128) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140203907735759) (lf 882783600880680974) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339626131) (lf 878294296514854936) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564857) (lf 6641539521041959993372) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 1112477079225761818) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 8191075029336124031002) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 131954482970736) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 9150422816960100646942) (lf 12953575599) (lf 12953575599)) (node (lf 8657838175) (lf 1071965570347876403) (lf 8657838175) (lf 8657838175)) (node (lf 70926621089857) (lf 882795695508586532) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 647235) (lf 8486511182484352008250) (lf 647235) (lf 647235)) (node (lf 16711753897) (lf 1062963870396186632) (lf 16711753897) (lf 16711753897))) (node (node (lf 96216999387271) (lf 3441009) (lf 96216999387271) (lf 96216999387271)) (node (lf 909359) (lf 1135017066924834888) (lf 909359) (lf 909359)) (node (lf 5839167571) (lf 1071931486091722760) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 5903651739295679725588) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838725143) (lf 783712101566103580) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 864785696924631068) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 936847139521822752) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 882790197950447642) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 8657575969) (lf 8855247895680004816936) (lf 8657575969) (lf 8657575969)) (node (lf 7181475939) (lf 135805525540958) (lf 7181475939) (lf 7181475939)) (node (lf 3260681) (lf 8191246189211708604484) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3490121) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 1008892088102420508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925339) (lf 9298239982621621616704) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 1062930885449515022) (lf 16040943843) (lf 16040943843))) (node (node (lf 114909770817679) (lf 3187075) (lf 114909770817679) (lf 114909770817679)) (node (lf 167130062766120) (lf 6641530511643681980440) (lf 167130062766120) (lf 167130062766120)) (node (lf 16443416773) (lf 129751901954062) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598984) (lf 954870333990141982) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228341787) (lf 8486340029205837201436) (lf 4228341787) (lf 4228341787)) (node (lf 1567320846489042972) (lf 882803944261713956) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 139105000128748) (lf 7305649331493499338784) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 122606352326807) (lf 122606352326807)) (node (lf 1613893) (lf 1008901985586118702) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 8781289765007005958152) (lf 15369789605) (lf 15369789605)) (node (lf 3375385) (lf 8781587036667273412678) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 810743600102408238) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 9372081028500401651824) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8191075022739054264334) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 95667175841838) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 6862999526919656341528) (lf 3557072917) (lf 3557072917)) (node (lf 15101255893) (lf 891794094777851924) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 8781541973183208931348) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 1008913530189774888) (lf 12416393353) (lf 12416393353)) (node (lf 8389140533) (lf 9298275991627431346204) (lf 8389140533) (lf 8389140533)) (node (lf 140202833862875) (lf 1112503470323793988) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841393) (lf 891800695740088352) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1318945) (lf 1080973874818842696) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1080969475228827712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 7674539163777948139528) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293473) (lf 1071978765695696990) (lf 3293473) (lf 3293473)))))))
set_option maxRecDepth 524288 in
private def p39276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12da888c35f2222067c0d88f77225b0364895c467015602bc02182b4a2234444896912f037e0eec2208fe32256083c899c7f922632384444855ea25f44b41dd835f222211bc2208fdd01b2034415b82e3103e23844448fe30b42157a896c35f1eee03641e48f7f077a447a895c5a71fd54446888912583623dea888d11103e607b47bd8f4507760d7c7ee80d920d60d841e48a9ea2233dec1dd835f08de44446cc8fdd1e8a03642338543019a034400e8021033a11841d2874706d544462378fdd01b2034415b82e3103e238441e8822907f22e441f482386c20e221afc47706be3a923b6c14f00f90d7e888847306be078c7f1435f86be1b1e2398fe286bf44440df81ed22563dec1af81a31e890d7e1af8f4486c722e43fe435f877611cc23a84411fd6366c6cb85af041e1fe43ff88e111321fa441e882311e606240c3838b05c60b9c3d2835f06c603b4078826f05260a3c3b691250d8d44ae88881ed1ef63d141dd846f1c6e018406a80cf056e448c17191299022237c40e512781aa033a414c8e111111b1e419882906361b1c1805111a2223faa892c8d711d1448e22182b722430d84157511f8eba2ad288ec06101aa033288dc1b10abd44661eb846b008a17c41f8511780c2036c0665111877a16a42398fe32222067c0d581b31e8a3bf488ac0f92227150c0cb511188ee3a9423784410abe223c4468889113222e4470882310e21fe417182e709460adc06880d501ae38dc7bd80790425443e60180a115694436209828f2217128c1739109a1de21ca883c7210e3a1662882c7210e3a163a881c00700fd43b6239846b21d94406075812a8fdb22e43f650ff86c2062287ec03f012d43ee033841d080943e616686aea1ef138409550f5889e43ce17c82f7005143c6307841b080943b6878847108ee166c228844d0b5216ac74f8fc521da3dd2878c5a91fa543be44c8822a1db13dc0f18590a1d721d4448849d0882156a874c01721cf11b405850e5854605cc04b50e383ba078419950e184e2400a86fc5ab0945165e23580b08b27165c22b8592a107116422f85908d331a7c34c84608eef1c741d4908286d31c743bb430d85ea0c3c1868369008e095c07c8028a1bb0bcc091834f061d436617a90d88f8b1f1446f87b890d321a422550db909621b286cc3a706d1435e1ab90a0a1ab10dc25947bd919e1ef2869c2cd04fe1a92868c63b0a55239e1d18357079507d6191831f03e9239647388e4a19f14ec0e88186a19b0cb41e550cb844e0f22864c0ed030d431e3e3884b91c2212a862c6c10961430e42c88cf0f9143060ba80928e571c4c39550bf87560b3285ec39f2161176e2ed86e6a17710dc25850b98d721ad47fa50b782f6024a416c2ed072a06143898349027220b285ac4f70b2142ce1d083caa16309d416650af8dba1d6a856c3ad0d51424e3829092a1570d4c850c3a30789416e16686a890f71c4c37790130e52428443d482d83aa0c6c82d87f28f6b1ed441650a98e3a1ce43b950a7a12e0572852c22b0791428e179834b0e120c3a850c8e711a120be38990a0901f230440747b7863620bc3db90a191a21ca284fc34b07894276336875c91ab235c46a509b8e0a1d6a84cc15f212f1ecc46d431385e60c4a845c2f521154256179834b061d424e334875883f7209c46941f783ee0cb40fd509191c21fe2847c7090eb542361d183caa1170e741b45089910222c646088b091871edc46186cea10f2eec3ef50858fc2209e4718826a1071d143bb50818f6e20bc18d48ab91ce22aa83fc5a91dc540b618d902d0fbd1d5e33b8756a0fb08c481a507b8e1a0c4283cc43d02f6025a3f1c40d19451ece3d987e2a0ef38742068e18a0eb0bd438e87450dcd41ce179830c86230bcc188507182ea025a837c8ab11ce1f7a5ddc8e710f50b4e39c877485a30b4419582d28507091414147d9909e1d8645c87d886170bcc185475d8ec21b443ae4b3396662eec1bb8bc2a0db0bd439f836ea0d70bd41b443cd8e0e1d7a1e4c3cd063e0f22834cc5b18e61e7c63b4c7b98ba31ec3c18c7ca0cf0e8c3bb50658376418e02080aaa0c313dc201505f856611b402180ac909b233c426505d86560f12278c71909e1402e022900aa0b7235c419440587b2101282cc04508d602b282bc35306b208ea82ac0cd019e0254049814b07560d64808458588ce12141ec806d01b2100c01484b3015612ec0668147031e0eac2c2821903f1414e46f8810a0a322e444647af8f5e2062827c65908c141360b68128a0972144405c8991015412629f86e6a08f1afc32c8676902723844095045858a02e2821d01d1005405e80b8812a083150c230503f89121b0425a503d8d8619da81dc037051e103c81cc05500fd40de32982bf055940d61aa83caa06713b4367887d2063238c462485591be2152817c80511c21eea816c8e7105d40ae013801f0c1e1012814c05b0171409e1508094a04b119435f9023891212d2810c3af0e72048280fc0b908860ab280ec8df0f89059e0b38332a037237c3f350198fd2405e47087c6a02b119c0564807919e201a25dc48b019d12e625c844d0975404e25f84ec82431c742c38776823b04740908028a0231c7c13b8332a01f0ea43a2836ca01b125c069500b88d60fc2804c71d0d46401e13f8618a00b16f42ea50038b7a1812392c7130e49) (ReplayFast.packedGroup 6 0x238440240f5914203d2441c8a11105217e450885e914f230445348a591c6231244cc8e31149224e44c88f2908322644204877917223c2262c8cf09891eae46787aa90b3233c42c483391be20ca3d3c8df0f4d219e46f88928d9f2334367486591961b3a431c8c70d9d218646486ce898b21dc262444b90ca112a41bc863089520d6433844a90672184225431b906e0c6a418c83506351f46419831a8f5b20c418d40f58fa203d2009c7ad00251ea63d480128f631ec400947ab8f56004a3d3c7a7002540a623e9028a38f00fc1f842d38e3a0b4a833c71d20cd10261ec840888030f6420047738e3a1dca1b7c2f506dd1dee38e877a8eeb1c743ba44cd87b613321f7c3d707dd1de638e877882030be4080430f85e60c3a803c71f200d186638f8618880f0f64203440387b2100a2e5c3dd0b950fb61eb83ec87e70f5c1f943f187ae0fc2124c2f7049140ae247902a89fb1c8427e51a9892e46a2805c3d72015225e45c8896a38b019c0b6803b084e024a8e1c33302de0c0c09451c190961eea8dfc48f08c146f624690b49177226445d51bb8bba17b437351a58eca1a4288fc04704c940c6031806506651f0e42287c28137104424f40998132005404d46c7854209921afc31b0d9e40c4418426b86be447c36391a508f23fba131c29f06650066135801904c546a603582c9019d46061a68128a2eb079c1995165801a062a53eca7d08f211ec7f846c788e21b1a88fc35f08de459488f81e3234a11c423d91a90eba45d406882cb019a005400e912320d64604555511f86be46942388f8307760f248b2911f06be469423891748fcf1f9c46f91b98fee083a8dbc43d012546d61518332a3671ebc3f751b185fe046241cc31b108e20e28b2c0d706be46942388f83077645d40d883c90eba300c0508b708fd323843f447fd8426020c8b287fca35f06ac0d88f1ca35b010c13351ab86a60f0a848c21311134244444488da2ca22328d4d0b91ff11d6637e8758a34f0d845fa51a59fba468e35c8feaa33f0f5c23183eea25b150c0f6912ca25f16cc2584bff87ae012c1f8435f86be11f423c8bff225e3aca807c2f5201d46564f389f30f0e27ba8c8c88d1172213a897d17106be11f423d912f17fe3ae4072846f0b6e46425ffd171232a2ffa896c197222300740664bffa2e244bc06f835f08f211bc8cf912d036e3ff47a983bd0ea6444406881bf17fd444615b9110a3431d0c1b4519fa2e244bc06f846f0b6e119c86a5197875a0b3a897d12f22e20d7c23d84791f120eec7fd83c90eba3ff43a99196a33b018401d8090a3372d9c0508bf8a3330d54866d0cd03010db617a83a706d944be8b8835f08fa44bc8ca81b11d01465e3608c5ea32b067c896518592de264c16b898ca25f45c42d9912f06be11f48ca83bb07921d7475d875323094656897835f08fa3a02897d1710b6644ba8c1c753156944be8b8918308ce11bc06c912ea3270284483519188ce44ba8c7c0d10d4216528c6c2f506d946162d68c58a3070d7c23d847d230a06fc7c78eb903da3d641dd918317fd462e19082cea3131f9c08a88df0fa546168b8835f08f611f475c847b08de110406c80d1056e3e3c8c3881f11c222248c19184a30f0eec17151858abe16b480051838ea640028b8c35f08fa11c48b88eaca2ff05ec11d517b837605c411b5171a2f60d7c23c847122e2078c7f75171a2fe0d7c238917b08de035c0668015003a448c068917123030d847a6517f86be11c41de8ff6915f235c457517d898e1b9a462c8c50d9d2ffe1b0844117fd45ee1af84711f060eec0d883c90eba3fdc8bcc75322ef443c5b851758ea63fda8b9c18b001a0ac28b8c443056e0b8c40f8813055d45be02081b901f204c28b6c01f04c945ae0508c02a2d30ef47c347f591421fd25ffc3890312406c41d4b6f95662dbc5ff48238346208a5b7c0a116dd459e0508b60a2cb22e43df5163804211828b0c55b22bf20a4436511583da44528aec2b705c51f563dd808591c21f52041c0850002020a1afc35f22b71d4c7f5513f81c644fa3ebc8cf0fad4566076818aa2af1f9c46f8848a2ab036486a487f91ae21fa8a9c275059d0dae17a836aa2a30554864914f84161f9c46f87f6a24f0184893514d80c200e406a8094a29721d4400c8451001452623091478cc2197c37351458776083a89cc361031544961eb803f08660fc253ec8191fbe11fc7ed481988ea11cc7f2435fa24a0d7c072881908ce1d7453e82b5008602ac0cf81b71e8a3fac89c83bd22210d7e1af8fdca27b053c09541998a86066249dc93b043a251a892d1252279450e39f836aa2830f74373513d9ef6206489c913ca27f10e4259513d87761104171881f11c222242af85ad1fd544ee15e82e2a2730af47525123836e448c055483d91c220f2888c361222220461c4881111be20ea89bc37104a144ae2cf855ea2430d4c1e251118886448240cd11101ae0d7c2378819033e44ac89b81d703563d0289bc19f01ae033400e8015035602ac7a0912388a2065a40cc35f2222035c40c81bf03ae3f7423390651e8a3bf486487e711be20747f5846701ae0ef417182b709760054055875d042e2ad2864c441219120661af911101ae11bc22080cd01a200547ee8467015606ec0db8f451dfa03b4891881906c222643f7818aa26b05b4049512f8d82)) (q (ReplayFast.packedGroup 6 0x4b3299ec4e126014cee88e83ab224d4ce624a81f322394cde2bb84e7080545262479148a66b0af415552ad83364ab40cb5333884e233a995d32b07cd233e2488067080a233c201533180ce0f6421388c6a5f3019c97c532f801a0ab2996c4d715924cae8c892e0a6530cf43935327959223cc424532586620b3a991c2410f514c8642788530ec21f0c98ed31d02294c4e01a805526254c7e2129012a63b001c03e531b8e8e4baa98cc06d24930f64924531781da4b5a1d4c74507521dd298ac3a703354c4e20792a926231eec92ec84b159300d492e4ac595722b141fb8ac8a61f12540f6911ca57b07342d092bca61b151c2a285e0a617197c91645e18bc217cc3735309a5c24ad4983c7cf11214c1634788bb0f99432602790c8a60700b402792a90f761ee43f4901d21914c0620c83eea5ff1fb400952fd80f60bec1428260a5f709ec2e38248a5f310a480952f7850a094297ac2fb04a146d61998173233905fe14d91b482d705fc0b58332a5e714dc96b85a1203647da978c47f1065133626686e6a5df0d3c18752ed8fba2242975c3a506d54ba61f089e8a5cf08fc81b52e583e207cc19952e3899e4b862d0922a97630b5c5d852df81f2066a96ec46103361d1c1b552db87de0fc42ee922ca5b31ef481d52d7838e14ec0c352d58ca60ab2969c06900d60cca8bac1eb22e94b46381872f20e54b3e23492cd89c20fba965c839110a13b446085330ab54b2629b81c32422061a963c01f04cd4b16355861b0d5d05960bb816506654b0e0ab883911094b0680b80baa5370f6494d52bf837e02da95ed2b5041a4aee1b187caa0e300ec83852b980e20cca95ac481256943260e190c9016d4ade0768114a56b073405b52b389e61332958c2c701754abe32c9040a55b0e9c45c52ab809e01f2954c15500f94a9e91e927d0f8d404e2479012a54b17a480552a3857a090480f52a18072038405543678c260b3a1b2c36506ce0d7a082c24104a204143d5529f8c1e191294ec46d0566010c058529b8cb246fa94cc7d70fd54a5e12082aaa4bf11a492f52958902074405d529382521c3c0955291873e0f1288bc1e3092a445a947c0db092e46a48719116a51b1974945c65b0dcd4a26094812b0e1e41ca943c70d06254a161fe82b70bfa1aa2941c74d0ab147a6329824123d14a0641b8894a4ff0f5c2348460a4fb194c41b527b8f72407482250f7809243da93bc46924ed473e32c848f0d7a473a93cd23d0f8a01ea011c02304c941162419044a4ef17dc5ff511fa23e0c3a861c3fd218640a2099c2fb025b04cc00b812ca3bf477c1f352758a8a1b9a939c5bd04e2181437b9271915a22642ea526f83ae47b2936c04704ca008c095526b874a22e2934c6531065499e80e923ca4cb125c88e526389ae045290bc03f242d49862198092a4bf17a48e3525d89ae0f9a92dc5e924b310c48055257869a1c3c18752558d6219ca929c74d0ce5494620d83f0a49f012c2fb83f2a49b102c1f845db8bce176a91cc3e90d6248e2925c3ad0ee9492621288c690c317544538860a48f1134922c4590ced20c64588830a48703340348332a4831d342b0523f88620fc291ec483239148ee3f6844aa473173433b523787a2015420787b110a60f9a91ac6590d7a19da919c53701d6062a918c4950b2948be32e865b245b136c26f86e6a45714c42ad416782f2059a914c40b216d489e1fd83e7244b215442452238bd60992910c03f09c2481290fc7f511d61daa90ec7070eb5486e022846b083617c41f852198816101290bc41d00ce024a90ac0ed0352061a0a3c333028e05240145213a03a02da908c7ed0f9602da907c70b09c9483600e8092a417090415652098c1e1002903c8490a6e20ca820c4932081481621983eea407019c0145201851a09428ffc505080547f627b8400a3f7113405551f9881e0f9a8f9d1f3055947de443855aa3eb133c1f751f3903621a28f8c46b008a02aa2efc2470bbd47be45288aca3db06d48e851eb8b6a16428f4c2c70559479e27383fea3cb14c443451e3892201b415b80d2a3c314dc0c451df899e04aa8a8c1b522a117962f285f90dcd477626b83eaa3b710c41f651c3808e470a8ecc8bb0d1d475e80d85370316003c41951d58a6e45628e9c4350131474607c8196a39f183c35451cd809e02da2efc5df2397182c2e551c9809e41128c7c49100da034a8a8c0f90255450e15e80baa25b0a8404b50f18e8a0ea41b550e5858a40a2870c1d1219e418600380b6a0ab109420250138c1e1012801c06d108d29f6248806d019923ce80e88f1857a40a2471d01d11c3013c46fc2bd0171235e24b918e919f018482a48cd8342454204dc471013520b6100882c919700ec87248c98e2e4382463c48d20c1231638b90028c0f1c5c30346098e2e1822301c7170c05181638b860487cf0f441f343eb87a20faa1f2c3d107c90fa61e883e889d71c6427544ed8e3213b2460c71920251c9e38987268e531c4c39444ef8e3213ba3b5c7150ed50ffe1e983fe87f30f4c1fc43fd87a60ff2180c2eb06010fee1e983fa91730bd48a148a1903229f2431c495225920662388818908f123c87847e5908e1f92422c8d710c51f4646b87d08f6321143d84843908a210a40dc84510351fc642287f08fbb21143ee47cf908a1f3a41bc8e1106d1ea647087a8900b) (q (ReplayFast.packedGroup 6 0x83c3fc87f70fd2407405d80b50882001c0c3548d869a0c2aa45c1b12289522603690128bc717d42f186e6a75f013c23b82bd275e1282a43c49110e621ac45d88670af215d40df84e701a6102415b85fd0d2552162ce948388e61282876c49f21da128aa40c47508e63f429cbc451272d51fe19e8300a8fb11d456490db274151ee17683951071181e13885bd0c0d51e60e69212a8ef417c114929ca80f11f4a0354758d86119425a517f81ce16e48bf4bff88c62ffaa39c475093d51c6328886091d323a43b5546f8bd611b41599234a50b016c80e8855250a02e2a2dc3bb05cd50ce2d99432a77f10e401c80e3090a4efca2d546d8a6e06940c35205807211ac902546ba036414c0c482ab270f06fc9c354698062104c1f3546780c20354a32d12727e34cec9f853378a62219c80e85a1256a07340269336a80f215480e805b27d602dc2739406a8c7107c259546180aa0ff2a2fc3e723221562a2ec5eb0ce9105e231841707dd516e233842301c612caa2cc0d728af078c53e545587b21064463545380da51461ec88c6a767106c5ff431586764eca0b0c13f118105660b0831502b1513e2339436a57301bc95c544d88d60fbaa25c6b918a9512604683590301511e242848709f9511646e8728a887013c23b9391a72201f2a20d381094150fe02a840f00f950b61e48b66905720ac1804b0190e21272571d42d15c60434580543d8d72128a580c10b18612b8e5808ae2a37f0f648df543b82aa0bfc56f4b019602044458b435f8b7a0d7a904c06d0922100a5b6c48f24112da65b38b6907c22db289dd0ef227550e6127838aa86f00e4055543588261272a19c487096550c623a86b7093d50be23e93eaa85b2b8c5a7810f16d150ae23b849c97db07448e64b3f8b0e0ebc3bc4b3d8bca012c1f94b3b967a2fb459d8371167d2fb659e837306ee2fb2909c04f242601fa601c60f0d520b345f5c06d20a92cf659e8beb06fa2fca5fbd42b18062fc41b88bf6a85750ac5f9837917d950ae1ba837f17d55076092941ca853104c018807ca84f11dc05c5425806200bc6af542390d6127aa10c84907cd438680d901d090243829e1c2ff1cad0db61b693c30475507e40387eaa83b1c3c188489d91ca22725bcc47701752d765bc8b5306f22d72a0dc49f006a4f5a994c6f126515066238849ea82f117c22b94158e3e1c743525413805e5046027807ea81f011c094537188b60ca403990f2a383470481d517185c645c4877937096572cac58f83791641503607681a7252a4064867540b99c240a46cc5409a062025a2bdc1bf09ce15eaa03c1bf0b2150168308186a80700e40708092a8034f6c20693ffa4ba21b29fec5370abd4fee2988473106d4fe602d83fca7ef0eac16753f588ce0364055530383424c0a9f9c46709694fc6049809504ea05aa9f7d0510ac54fb624584b2a7d7016c1fd48cf807e107446753e981da14dc9f3d1d502320de42b053e5885601141f752158a6e4852421c84311214f8e3f88890a7c3079411d53df87ce46442ad53dd88da418a9edc40d26f14f6602a83faa7af436c1f350c982aa068407681150fa6407480d90c8a3f700e48fd9126a7ab125c8935085884e025c28884028e4b0c04842815c8cfb1bb439246758cea114c33e53d38e72419e2c19066a7a300a487982790665081609c820502bd4f3e39d873d08c14f3600a801f04d14f2e16581e101a14f2615f82aea78f103424e53c58de21ca29e1c39d23190f1e11583c6a78301b424880cea77f019c201850b01254ef61d686a105a54eee377815b212e1c9a9dcc69b0ef14ede23191c6a76b04e49d9c10f02b50db60c8836ca76311dc24f93afa70202e29d6c6590cf14eae39c8368a7531b0c9d3c465096144ae298912aa74b167424d53a3a6e6026a9d0c5a90d66126a9cfc1d723a14e3e326874d0cf148ae2ce922a915f06dc9c7487f915e21fc30286cd09d9090e121827305594e763de9344a3df47bc464534380aa14c49a1482b901e20aa98ad31523a14e6e2a583e6a733078c11d539788be19da954c02d25514e562a19393837247429c8d377093905a60be816906654e3e0ed8236a427484c3dc538d889641442ac538b836a076c8e8528b8cfa19dc39d928aa71312540f180cca70f0adc0685385a42621aa9c1c5ab038611dc9be849ca7031f3c43a537f8a6e20cc435537d90d640748e6537b838602da9bcc5ab09394dde3e188748267067c09953758482094a9b9c85910dd4dc6439849ea6df14dc41b523183c648c29b6d01d10394dae24081cd017545261ec91488c27184c1995369902640da9b3c01d012d4d962a181fca6c7212c1f353618cb21aaa863c03108fa103c8e690c707d14d7e2f482b4818b115c06291d084bf1c3412f51d9a3b220d29aec3e910a2214c40587c304a6002403f523ba476062a9adc36b0e8e11828dbc175236d4d662e6874d0cf54d5e39f918ca59f010421892cea6ab138409753538b9a402a825d04b04a5047e014811f04d14d4623d927ca69f1f0c03f534d83e20332966c04108d64b329a5c54108c14d2602d847d016d4d1e27d8402a68b00c41f3934500f94d0e29a85330062103c1fd807d02764d0a9a2c4cf22794d0e1f383e907f60ff426a85bd20654d0621e809884bf097c839525f886a497a8fac40b23e94cfe02092cd8862) (ReplayFast.packedGroup 6 0x3a6c02788cd1f9211dc463881d20c7407446f4a718372418a463c0a31d36231c7b882bd299923364638f7101463a6c3608fd5247a0b143e690ef2999231e4668f3b01463a6c35881b7118e119c0728abf00863e6c1478a711faa2d0691e82c5168129c653884892971231e4638fc91f9e028c74d86b10b3a4eba463cfc9119a3cec0db81db0a86065c00e8025219e102c20888c71f81460e55788dea19f028c74d8477009e237c0518e9b08ee1ac4557d01d284523360518e9b0d62460c77980ed034e23347e48477155e1f1c80e87e910d6433c7e7849f1f92102c2088fc109ee2db43624aaf81463a6ca2b88cd81463a6c8c18ef3119a3dc40d3846701ca4e7c91e8aaea73f03b43e387e9219e3f3c24385b721a923360d381c3077605544665183a73e3f5c3ae8753077a29ec7b883c90b5a460c2578c5897db12045f6539f81463a6c9cf9457809e3f24a16c47711bd4e7e0518e9b0d624074435939f1f9211dca4b84a0a73f01040518e9b273e3dc40dd8abea73f1f2c1b181c3291616b47eb526f857a403e46f8b41a6da0b82466c8cd04164aec8e64abf88ce03940554a7b88ce03948324a5b8b561282051c0a3157e3cea051ca7b1ee2296c0cf80a30b361ac40dc8ef302aa0eec10987ff06c643bc43894df16812afe55f80d914f63dc452d819f0146166c3588537168221b44149494957f29ec7b883bb14b6067c3588361157e2d04436886b0fd2204c55293c9092e3f5255fc48b29be207c40e87e9154929ee52d819f0376538a52dc6b114f63dc406b8abf00864fd40558fc9089a11448078a5b081643b4436886b0fd22a9479d81d7019a00748914aa58a6e0d84a48800d28d5296e5528a5aa01f06cc0d58ef324de3cea552caa51f912dae22e86ae954b1044a6b4a7b8d622afc02193f5168221d4400887321de07fc051859b299a0adc15f83bb0362522ca2d8fd5042606fc806814f00f2055400e8ef30256144ca1640a38d6229ec06c80d71f923dc405181bf0b562a945a040a394f6035c7b880d91f9216ac05180a1077606c41e48b6a81471ac453d80d901ae3dc45a0887510023f242d580a3157e010c058819f299e403c7e781c71e7606e477991a782aa0eec109500f94f6036406b86b11ee22d0443787bd157e010c05180b110d621547e485ab26323f0402a847108224aa41fd8ef309ce06e42c98f3b201e469a5a0cfc921be026ca42840b2979028e53d80d71ee203647e48451014602942d5939f28ae2d02a6dd4851f9d515e0d781a51de6474479d539f94f6035c7b880d91f9216ac35881bf017a2a94876809b0816536c7e04aa590ea2004a454a7b957e010c55284671f924e7c05486b114f616ac7b881bb28ae3bca9cfc4671f92114422680a7273e3cec1b081ab14ae297c807906b0b3a0e9c2ca8fcea73f218c7e7859d14be06cc0d88ef3273e3dc2552cabf008602ac0cf8aa51ee24194a71c1b71de63ceca70c53701da0d84a4887ef10823f5ca4cc3bd29314f2632993c8a9bf1ac417182bf155f1b047ea4aa5954a10dc1dd81ff1f9216ac1e48aae954b2afc02180ab27da3f24a6f8ef320ca06e47b88f3b077616ac1b08aaf21162a92a6fd3ed1f922afc02180ab033e1ac4a2b8f7102aa537aa2bc19f036e3cec29b80ed06c2062c3f68871290a026c7e794571f81537e7e486b1077616ac55c821308220d8c7e0887100da536aa6bd4d71f8153761ac82a4a9af52243624abf94e23e6c017828f0d622afc7b894d701b23f242d594a31f820f64248806d0806139ca6d887310d643bc43388c71f9e14c42398577037e034c15b82e0a9b70f647e49485118e3f3aa6bcabf1ee20f248c154a380aa1044a514abf94e23e6c017828f0d62035c55f8fcf0a62535c7e4859d08e65214435886f10ce1ef4a6c8fc100aa104403f54d9892201b453e8403037e139c2bb54d781ae29c42458467297316e4259433186620a9255fc0d728ae3f04a5c8abea9ab16dc25954b988223f24a59c467286529c67cd802f051e1ac42058a71086e3f24a6a8e9b297252cc7e785ab1ee2515c9c48fc1009a528ea51809aa9ab00bc14794d38d625292a5cc0d729723dc2538c63d14e23e6aa43c34f061529c6205802f051e1ac453884ad1f92128c43787bd00fe013c74d80d729a23dc2538c40b005e0a3c3588a7109523f24251886f0f7a01fc02780551d363f049e082b7290d534614784a310e643bca2d5487851e521aa67c19f228953363589186a997035403684911b0a36249e08a7d0756109c201840509f609fc199816b05460262a43c24105c2207c877881310e60ab4221849e8d1b01b443994871176112434651fd891a47f2a58d4b1017153260338094a98f139c20454c586c2194c8eb54c3829e084a8c1cfd70eba0efc8c154c1a2be157aa5fc03900c20252a5ecfc128a63f3aa5dc057039202daa5cc5af1fad52de0ba8098a96b1c0c86e54b38b463f5a55fcfd70eba1d4c55f516d802a45b2a58c7cd11761a42a57c68f117b206c45e54ad890a108e21194ab80ce1012a54c89b0f9e02daa53c5b90479518e2429462a94b11dc027849f29474ddc03f54a18a6e070c0c4549f80724052a4ec06d0975526e2cf8fd6a9331d4c1c454978b523f5aa4ac55f0ea63f5aa49c445001e111ca4883610fde1ebc158549186c206ac0c5548f8386)))) (q (q (ReplayFast.packedGroup 6 0x12540f983ad01a547d6022944ca3b711ac8ed50dd869e5072673c70921b9177e32f85de8027004c67351b785da0bbc88fc653056142b66cf849e9b871e9c3dc807e9b83102ca184db5a23e00626cfd0db07d1362e210848528e935461e082e29a5f0e7c16a47d385420262223c5310aed11163d587c8887f00ec8db4417a15a1a92015c5a90941004e01580131a260104aa580131a260bb4175819f037606e46a88d2f0776528405ac7ef10820e12009c013005a00cc01a8cbb1ae6362c21992771b85004e6e0843f033e105c6da8477005602cc17882ed05d6004c6c5846b20b211140228cbb01d202d40db844707a634bc6cf91d70fa604642679300888b004c6c5905908d60bc417782eb007211140708d9f1aa20f4c3d387d310d604648fa937880270bc417783d1276e1d84009444585e20bbc175846b20b2541407084cf1aa204642d587d30fae1e9c44584450ab537060278cbb1b82362c92f8dc29b83013c65d805b1b3e10fc0cf84171b6a135c9db87d72662222c9158dc0887f00ac21f804f197600e4aa5d0e71b8510fe20b8db50056165c6c583d108ee0bc417787ab0f92237a20bc02b05e20bbc8bf84671976013c01684170b2e02bc0588d8b01ca010c1e88d511ae61e9c0aa828f0f7201ea20bc02b22fe32ec016804f05e20bb4175819f016a0f4421f83d31b16367c0229059082e03942678d51023205543ed87d30ec2210480e87bf017201ecaa4c2d707094ede17882eb09ae046205ac2f105de1e9c3d587d30fd602d22cbc0450b2d02d6176819f276e35440db80b4a76f0bc4175933582aa044a8e3c41d238d062e21793b6805700ac6b982b31b8500ae17582bd266a1ebc3e690291b3e00ac026804f197600e40c580bb0002205440382ef04a20a14214809501c235440e693311b81062e015804f19764cd440b87ed107e110423b8db50316513a015d3350f5e1f3440a82f105de237c015843f0f5502d68ea8d2e80574cd43d787cd057a02d446f844108ee12046da8dc1037e00ac99a8817107e1fb40c5944f157e32ec6a8802d0386344c9ca8d2e83170bc417682eb033e062c69781b71aa20eec1c2533585da0bbc99a554780aa50a2aa2d3ff26f1550e238841128c14cb60d7932caa8319643545135807644d28f3c5fd23ce164285bc06101b642daa9fc2b520b154f603194470a5554ee8228009206d54e62468460a89f038ca275537a6a221b2a9ac19708ae0332a99c807102954c621b9474aa5f14c423f91d8aa2b11cca8a552d89ee10945b6552b80da4c7aa7dc47329f554a602792b4aa4f10dc25a549d8a62157a8a0c3db2281431624490c4a2ab122c8aa5325a64a07e22c2c46701b2122c20f806d293a161453e84b5080a09e41d5869d059d4c5e0d09316aa4b06e407c9344aa470acc33d531d88821272875c5ab082600c426b8155035e43ac3e187dd263954862189118a22b06e488a52b783424adaa8fc02f051e528aa8ec42b2015546e94287b8aa3301ec0048252aa2f01b4a2a55158b3a12725ffc42d0be22ffaa89c4ff080154461e9853108f220ca9c5c5432715543e3b186a4aa130114234842d2a1154362dc93a8aa170114a855267a4ce21aaa85c469081654262f483f0aa0f156c2398b01a0a22c0299bc481266d493e234924eaa0b00fc20e83eea6fb11dc9be9378aa072124429884d203a1f0c43780b900fe0b6424f504ba0960fa2a80c28f009e00bca7854ff8fbe53f6564815aa9f7169424e54f9809e52a29f5c40f27d552a60e684810b4214c4a5454f789ee1492a7ac47726f153ce24080b6a9e301fc951c7b9203a1eec40992a2a03f0af480f534fa69e214aa77c487096d53562dc84b88d5b121ca6a46a78d5a1164353523b86c2194c91d54ed81f20652977c56d02c10496387812525dd53ae1a38726a9d316e425b54e78276056aa72c34b20e71c2483954e386c23992a6fc3ad0ef11cce399876aa9af0e94355548f834a523a8b2d05320360abc155844922c94b0624192c123d152c624194b0a99f4e0494a54cd8842404aa59c05700b21f42a4fd02d02bd526e1a8830ea50b11f494253af84820942891c3690d49049e38781272129433600580b8959f243c01444a986aa0894866442383ae06dc89180ab003a113406640a3a75e028c71684231d36037424584a888472b3c7b88fd707824ebc0518e2d0d6202cc15e80e307922a0c17182d10d3a2074244901d11e2108c7e0517f81c6527a860c03b21812b3e0518e2d159e3f3c9d780e7087252ca567d49b275e028c71694cd1faa3f5c2dc856501ce1d94567877907460ebc8bf54cd8d824ebaa54d4a90aed226e3e7889aa99714dc1b0949123664f22a5fc359066512a66c28d89007252fc2549466a97f4ebc0518e2d08ce10e49f654bda6da0b8a9d7cfc9275e028c716847708e23a6ca658fc0a75f4ebc7b886c5014638b46c28d89007203847eb94bd1d3601849478179273d52f67e480a31c5a1b1497c8fc10d6216a4250949591e621aaa2bc3bd0ea61e929d7cfc90d8a028c71686b114b621cc43590ef203a515c8a18e9b01aa4f5415b82e1050a4ebaa2bc6c51f921ac452d81bf014638b49328e9b039a3f3c435901d266223c47e0542385c20cfc17153af887a52fa9cfc0930c7a0242867c241206d23360368028918f037c9f640a38146) (q (ReplayFast.packedGroup 6 0x32cc15393fb196f11c4722952d1c6d32ce12085ab196e32cc32b88a50fc20eec0d8948b042604e40ae82fd2401576e14681c102b9576698c8e46a70f02848b6405d80ba4e1c72555d79be211d432982a6a70f50c496fc87321de203635b875187760fe615f82e280bb54ac02e4387820e1e9a02ece370486017402f824310ea200443990ef092e16ac1dd948b270e0b8a153c83727f614bc29b8e451c0607b49c9424388e2017caad405d80ba017e35c8e4c80bb21ac42a8873112643bc436884b1c6e11c424b867f196e32cc02e864d0caa195c02f800107f60ff42fe824307ca12fc1dd945b05c609c415b86af0ec618144568e4d114a16bc3a887a4848721cc877886d107a19fc12583bb28b60b8c13882a7200a1bcc37c838680bf21ac42a886d109611c412583e907ce1bdc406805f048640141fc424390da212c1f483e70dee32dc659824b04852036436884b07d20f9c37b886b10aa11c465b8cb304960fec121c4bf10c101764368e3708e219fc1e888370a5e4b7c02e82b701862034436847110d62154409824307fa002415652df90da0f4471b8471106e14bc43588550cfe013405e83fd0486203601a8df1272614dc701424390da212c409824b07d20f9c37b82432009017643683d108e220dc2978813201a017400280351be20ac41ae83611c060a0e0dc92de80bb21b4238886b10aa21cc877884b102619fc65a8cb71966092c1f483e70dee0eeca2d82e3050a0aec15c900507fa002402e82b106c2380c14183351019575645888d897d712445f555d389224fdc13f9054aba322ac4174769850a0992161c031286221b442583e907ce1bdc43787bd10d6215443988bb0d6e11d4aa3946127b217fc30085d502ae054c25f88a3115220e4a388bbb11860b0c348876909d9573e34885bd09821cdc43055a58dee401680288c51156228a21fd5a51b665694655957f1b3a353c06a806108e2551421f8d10ab9b0354ae5c061087d05ce3b186ae82c705cc0b152818a764a042bb512d807a10f489655c9892e571291dc53b2475571e21e82a1229956f601a84d72aa95696655803901aa10f48a695a52b79571621e9464ab8711d42388fe8ab83442417055bf8b3a156aadec03901aa0184a32890921e5354635c8d50ab7750c4adcc86d2b6f204c86755b58bfa56121dbc3b705c91eb615c82bb0f5956ce21e9070a81f220c460480da102203414a41638606503a0a6c16301ee0532ad8c1c72a5d56be2fe88732b5b22ecac246138c261012acbc3a5059d56163299584a3c70b8c0df91e2aa5f068c8a24cabaa5e565cabf95ad1956103c6c955ad88261034653557f892255faacbd52f1b661c8438f840b00c2101c2068d9ca4c70694018815501da498a888c49503da44440ce55898f5e202c9ba82d9241545d629b9174aa5f54bc6d78413081a32d46cc806107b200e4879552faa5e565cac495a8ab57084c4448562ab533f742078e3eaa331ef4a8c5175834a156a141d1750c220a0aad3c0f90086113c2288029272609148ba55a585421134ad1c2b50159568616581f32019567e1e085a7041d567614d86110c9147de29885a1035e135c8fb4283a2ea030c141559b87760bfc1c542638532098a07ec0fd0339566624a9464ab2f1034209952f1c6e562606a80390816519422680ad229a0a8415a552f80da56249248491081601b420285fd291254ba8c4c155262e06840769188ab2b068c1b093c923660622a97cfef07a254bc85c8ff6aa5f3fd432982bf2a5d15de0e3853b0aed564e1dd81a306c20b8c8b2881cab230eec1b08c0eab1706bcac5558f8eca3182ac6c0f9037204aaac5c4d725c15626ac484130922102c03684050bfa52247098e4b24921adc3298e4508ea520c43988bb2b094fde53e93f727815626205849128c9561e9fd886cab0b0afc3475583837e463aa32c06101aa00e4a3254ed837253b2ac0c5ad077e083a011c01700454d36034934caaff1c7c390806d081155f629b85311c0155ee5649157242955e623a84711c7155de2ce85a91c9155d60b6919caae73d9c3598f68aae316a470b556f95923b4aab6c47508e23df22c6c5870b1a149aab5c59d0b523e32ab4c59d1f15559e38f8408a5ab090496a556588f64f62ab1cded1bfe4c5c71e52f18a62194c97855618a6e14c47a541898a76071c0c4555f8abe158c22083e10939557617c82f50335556e206849eaab319349295419881a506214ec29d0121231e2dc88c6a9430374a5052758a8e49d2aabc06101b644d2a41c5a5290555561f390dba1b6128aaa9c45108be19eaaa8c86d2909553e24a81e301a1553600d802704c1552e22684590cf5490e8719242a98b0d2c85951a588fe4692a50c48b292710eca3a549182c6467254eca7f0d162a72a3fc3e921b65452825c037209551e60d594c48e4b0cec39252db88624b6a91bc031246d4b260d292c8a5830b1c960544d890251e29edc47127b542160339084a7770d249dd53b586764ed29d0c47527414bce0d292f2a7d711f49f5541d8a6e52429fcc1a5294100460089492a6e31bb439450c9805a4322262c32726e10f1e1a583c681eb0bc407a43d587aa13128eec03523b9108e06b8422a79711f49fc53c58de251fa8fdc0d523f54ede19e93c4a67b125c9e552b38a7e4aca980c049267947560d491d4a457) (ReplayFast.packedGroup 6 0x21bc26790ef10ce1ef4a3e80cf27760adc14782e0a8fb0074026806d00fa3bf40a781bb02554eee26785310846125c06b80cd037e51f422393bb2bfa3e929ddc4e7092e03340df8579019e46a499e81ff2afe536420481690d3a2b2c52882210a3a04ec5598ad70f124eeaafec0d723524cf46ce8efd02d2438c0dd8303025945c606b91a9267a078ca2c85b52a9e36646ce82b702d208ec1d991709adf00c4a51809b051e35ba622c05d188a57f4aff560188ea391aae9c06d2ba64f02affc3d128e238dc72594590d6e391414e92f110d557f662294712bf754ac71b55a78e421c742c95537a3524cf424b82f30696490a622c3d1188a51c4ad38e4b0d6e14c4a9b829cabf30afc329824123e5569ea3895a710da5452ad3c0d7267a125c65a8cb92352490c3f4884b159237c402081bb084602a47018323056a06ec65c8cb52386560e075941ca8fb34ac87a957b20ca343a622c47101ae0f44a388e4503c616d49c48015188a392c2118e030a6e51f40b88df124d32b249348848a8fb08dc0dd8e4d28fa37c2622c0d70b6a078c65c8cb5267a46a40b48237036e39343ae906b1c0616a43a98361188951c601c843d216d4e9632991d8a65705fc0b38098a20720dc45b506f919241bca7e5055910a1f94a7e42c380aa00c4161807e9957124482a42c3a7b20ff4aa3813b05851ff63279470887f06ac4a6429d88e64e920bcc03d02f20a72135c71b0a5504261cf82ce80bb32ac21f805d02123e0a0c4c1a30311042671f826b0211095e81b912907f104260188fef04ae3eb414781091e0a01042d083bb03624cac26791031e9a03e40dc812b029e1ff2881c5a1038e56c43fc87fb0fd21ef4881946c82130a3c0aa80830f761ee4402881310960a3c01883d1048240dc1288ff52a563f7402a87a702120f9a12bcdb31b5e00c4021932d1e0a16841dd81b12656133c0c48f4d01f206e48b7812b0606053c10987f90ff6212c3de9345009a0154ad38fdd01620f6412b4189ab621fe43f48188a29f071c8a79316a6432194441816084d738fc1358f82a0671354268903284d7475c782911504d63d328ebc03102aa2b2426b81af264109ae0d2836104d6214442095f884d70d840d2856500620fa41f386f709a257ec80d916523ae478415b958304d557ee41d95f9a9323fda8ebc3611b6236b480d885522ca475ca0e91e1056e195432b8007037e463c4328fdd110605841fd47d995921f6493155f787461de2938c4dd24e157d6421838a80bb10fc655805cab0f1674ac3849aabe706ac55253ef9592135c0d793ef109d578e27986e6a9a31d1c1b75273838e14ec2bc520188e235bca1a425784ae00a289ec1a303130d840c44d6f80aa11c4018886d10d621bc42588550f7a51a41f4946124e601fa6b5c27120090ed60d3915882a749247c5405d82a601741da8f651ad650c47c78d6f2a563dea6b7cf65051e00c41db94a29ad721bc3de903b1ef600c4147807f009a21ac1e8931f24923e3c9788f88876b054c02e83b51ad60edc2514d6b8b523e421dac3b51ef601b4018886d10e6212c87788bb28d20fa426a8d6b0d6e48026b5c24b1ad611d489e4d6b9ade3dea1dac3b51ad549c607d92b2876b11c41da5201a63e3e3a89ec2bf2b0a0b8430385bd24e135bea958f8e9ad7026c1dbc6b91f210ed602a824b1a923534018886d10e621ac437884b21de21543de946907d24f64a30954700fe1bdc2de813b068a0a2c90085d50d6e228c84083b507f1054e02e913d02a50b0e46090891191054e0a9943129f60b0c1fa95f102a64c64161d0df0d724f6c7f54157821209420a9c03110da21cc437884b21de1ef4a3482c300da054c147808300fe053c0aa8009000e055c35b9319076e1fa44028813099e01b41fa95f104a20bec096916f033e4b5c98f95e2876f4c7c7884157851e0b9c10494d082a701b4436884b28d200c41f486f707a2134498c8fb302a61adc98f8fb682a735bc6b5886f0f7a21ac43990ef10da4bc49fd95ef0caa195c041807f0d9e22940ab815300a60edc41c42c390de1ef4161903b0b56468ca6842c3806221b442583e928d21bdc43787bd10d621546b58d6f1f4a0b0c90055f1854e3feaaf7c28f2a563edaaf6c2412bd70bfc12855e9851e0a2c7d2900508e25182aeecee720763bf289ec05d2bba44f4a1894fb1ff64f6caf4513d8086092c018886d10d621bc43a884b10aa1ef4400946907d2133c37b90eb2bd61adc89e92012bd144f67fd8f1107761694ad881b1227a3d62af5c03110da212c1f494690dee21d4400886f0f7a21ac42a887321de1d4412583bb0b56522c0df82e324020adc8c78fe8abd34c647f455e78d72579635b9000abc740dc7ac5593857e564aaeec05d2bba578c35c93db2bc1578e35c95e2abbb577486f51e3a3c6522aaeed5e307921d74aee55e390da212ca34803107d21bdc43787bd10d6215433f824b2402578289ec1b901f244f410955e1aa563faa1dbc7ad076d577e32a865710c157761e081b122f1575e1b081a316b14806238805528c201fc65bc28b200932ce0d18212854f54ac7f1405d99720174709405f8b3a384202ec05d07a2017c725943110da212c56495d71c95017e1538cb300be127a659d4fb196d0a9e710803707a221b443a884b10020fa41f385cf0ba22b242688df1100a))) (q (ReplayFast.packedGroup 6 0x59ae17a82f3191a3254b34c2ff06c22a52a00c471280159162dd8524a4070bdc17c83d9240544462a1911098670184b224b5996e20de45ac408b8ea630ca043c087011643cab33c6bd0ee9296617a82f314ae29541b88a58accb03b496448c38d6e32f243cc12b069e04c226cc8c310f21362386c70d0dcd598e2d08ff2860b0c142f78018acc31d4c2af487790ee21c288fc653223d597e3d78537106949662e69258acbb133c8fa565b8b2a13fc2cc52b383da034a07fc0ff2565596602a840d10da21ac437884b10aa1ef41f4954300fe17342fe82850c85595e3a68562a23f14dc1b088691036447ab2ac13d2065594e39886e6aca3135caf88ac881eb04f407a564f86c23cdab26c361223d592e9788887293959263848312ac8f0d848b2886aac8b0f5c01f90f2ac8751e44355641807e10ccb2054af8ca652bc96a564182d6024ab1fc98f049e266a089c033035a0bfc089511f8482447ab1ec2ff04a958ee3b1858eac7334446878332a69b12549a65637a90e0262a48c141251137166e28dc7066542be36a90aea36b52448da5635801a0952b19c657106558c602792a8a16b107c2a190b528a207bc95c506183864184a365101899e44029e3c471278d4f469e8827d066501de128800700ee044ab17d3311fd558262429608ac5b1bf43ad4cd5884a3352b15c441088645cab14c437090e16cc9d44ab98b762ae2b13c5a90ea6557ab12c7e502b553de3a9912a99ab16d4a7b41d9832e066c0ec836b117219743394cd399a63354373562388ea3ad2b10d52d1d7142d62d984852169587e3a98562ac3b03e40da8128ac37070ca3650dba1b60fa2977d3cb285e4d248148273118a4224977561987461aaab0bc0672b65489617c9224ac2b10e425a56138e3e1c6c3245611892a07b406654b7887252dab07c4392865583681486852795582e2108485096931161798c44ac1310842585607ac0e3f842078e42ac0f10342098e3aac0b54cc9ba56038a921182affcd8f081e32a2afec1db237957ee2408832abe3213c3b0811aa7c74f8c2b055ef889641442b055e980ce101aaf0c1e50b2157763b294b0a40f481c56455d38a621562a6ac43729a94a7e212929eab870d740ca55a98ec656a29ebd3d7093d532621494c8ab7b17bc3848018ab5317f434a553589ae37ca388c72d0612138c38854d9a5f23e82a4ec5a12939531e1b09164a8fb05d489640f581ea21921c3c38700f950861e08212a5eb0f741238028a4d30d24394522585e604ba29cc6510a7220ca871d2f5025d409e1e08fea988b0d2c1994b35807a409a211c72f0a550a9e0368491080a031e9e0827f27ed0176211805d018e102c62280d7054e574cad44423854e031c02e840b188a54acad441d783ae108a165c361279105e60b880c9837604a2063c05d01ae0a9c06380150072075c71f8f4d019206fc066849702f23fd2064c2a700ba031c0eb8f4d008255ec78240c7854e36cc6d7805d01ae108c7a680c714fa3f7459a82cb1fea438c71f817900d603249128f0502e206ec8b88235073e490a912c47b23f714dc1e8926882f3035c53e8fdd271203347f7844d20ca05e2871d47100b90b2e2118f4d166a035c1658ff720d61d741b0875315552cd606b8a7d1fba553c06580d11fde018422684971c7e41947fa81799e0a35bcabd8ac90ada4892063c2a700ba108c7a683d1037e078cabd8fef1e0a031c7fa847f02f20adc29b8303a996194c0f0c00d23e505e606b9065089a06ec0b881dd03c2108c7a68db31b5e033c8fd801d00d638fc09581292386438c1a6834b1669031e02e80d7054e108c7a681bf2af63c140dd80a902e207740f08db31b5e46a4871947d056e031c0bc8e3f00620ad4181812d03560d842679165284105e60bc82b4a8fb035c8d49065089a06ec0b884231e9a36cc6d793d5019e38fc00e812b0252470ca9b834d166b3eb411e828f0a2606ac59a5225a44a55929ddc4e3061204ba1b3c6a10d46190a153c05d054e0d9c00a80390082075c20980d7271210347018e371be2391453e81bf0b3a32ae55293e324290d9e20993bb081642dc20680d71c6e01b453e93c1195607841b353bb8826103420595fb188b00e485b42a780ba0a9c622537f8a2208ea6b7cac923222a923b6c4e7037e111a153c2a72bce1db406b82a7008200549c48d6f26fd075e00a801701ae075c0db9534a6ff3c2c7fd9201a7fe50c23b6c2a701ae1db4af38d6f88e6127c43588670b3a35bc03692009adf11cc24f886b07a24bc46b78fe8a403124453e93c127ee06fc13f94c7088d1db6153803107a2108c90095e701ae078ca2c85b52712553cae1804d00d60b3c24f839f10de08ec3de876ca4033fec7a984752862194c9bf42a781ae125c1538015008601049c480cf056e480435c8ffd2a2a21b4437884b0f7a2b24a9595dca40319fc0188d6f2be211cc24f886d10e621ac42590ef10aa51a41f482e10dee57bcaf45171819a0074094834b04692a9629b84d70352156a153c67f054e1ae45528ffd0b3a545443787bd2bc240ec9004aa581ae078c2da9389009a45c4af08471154945c601887b9109201f4564814f046e06ec7894aa581ae078c2118497203621549ec84e70b2211440558f5b033e2a92153c4970cfe00c406b8d6f22e20a9c239859d053a5554ade887310d6) (q (ReplayFast.packedGroup 6 0x11ac0db94369a970114043816d26a9328e076941c991f01146518ce1191e497c6424d2199862fbc6634c8f80ea323cb3d4c8d88d23232651c04519463482698d66b191134866198087064e0c9418e832905e632d4a908d6d054a0a3c06b846b14d6419417f963899a716a46e44ca388d217a491f4c8f88d20c9c1948073191b17a49284c8383b6067203bc00900ed303e12086b7051e40dc603c2bf17f344a41704bef85ea0bccb344b598d72368a060c2bf01812c768848d50956300c4b2c4a5988d217a433948c3a6da0b7a060c2bd19d102262d580352a8a135c22093de810f030404480871a622ccc6a54087956211b41938325205e030404488c3059a480c37186df0dae0c7437283c3163a021c15e8ccd19a60acc20683bb14b1021e9018b331ac610341dd89a9182a021c5414b3380720bdc17982b30bd609a258ec327064a0b346af8cd105660eecb3e4ab1a05e030446192031b323614670847111e24074435955b0d723722461c039063a0bd4179806101aa43cc22a89051206447485996888113030401c8325063a0bd4179808900c20354879890512060f0cb4442e9887a2422044d02f01820ba44619203011234dc664847111e24074435955b0d723562044c327064a0b3418e83c301120af453f8ab101420eec5ec4ab1864a0c741e182f505e60eec6078c0706ee2d1a53fc3bb150529e621e8a8481130c9418e82e9205e030446183c308da480c01c86e30dbe1b5c17b86e505e60be4669840d0776296453c80a1120e5a0455680290ce2022492c8ab094f30bd49b295d7198d296601c80ad17f2264c04348c3a4060c9c1928d7b1186334416682bd20521f348778d33064a0c7417983c307760b7c603824f16b1230e6998039064a0c7403080d521e60f0c432c3bb120d0ba60609203205e3614120849905d20f4401b805d1a96320c6cc8ce100b6103447882bd0f8e1f2480e881310961ea442c886b24160f9c1f484c3285e53ec32b86550dee219409e940e818340bc53f80c111860c7419382a505ea0bcc52c83bb1a620a3c535837114d929668178a7f0182230c192831d07860c9c15282f505e62a5c54f8a6f06ee0d841478a591a62357c69084130372475c67b48c3864a0c741e18327054a1b8c36b82f3191e32541dd8a7924b25a04558861f8ce217ea060c499064a0c7417a80e90182027c05080bd1186323430f8c8e9187126453f80e90182028404f80bd11860c7419382a5064a0a3c1e18b1d1a3a0eec5994b1d893229fc07480c10142027c05e88c3051e0c7419382a5064a0f0c17a82f306c22ccc598837d1771230e192831d05ea34c4690861f878643d205ec2f505f20654aae80bd08b643ca060c49901d20c741938a7f054a40bc17b82f9163a11b4b4296870052013403680bf018259c4461942517de358c6988325063a328c30f83cb1af20f045ec461f85b20afc6ba86590d7a48d4354861f1809328e192831d29462ea416d967e97df40bc53f8b1d08da0bdc17c96870052013403688c3284a59c418e8327054a0a3c03f87bb0f7a20144378ba905ee0be458e9687005201b4817846d26ea0afc2e692351b1a354c9ed8da0918759c418e8327054a325464d8ca30482230c8258ba90b9a0afc91a8cbc91873254120847111861ac435e955b2cee4da443648c3848211c401b82f32a820fa42e6824f246a230c5f7554190a221243d78855206e0ff465e85fd2a815a1e18e832714fe0a9481782f307b259c4b438c9512de2654b1f862f133e330635c8cc0ad0f25bc1478d31064a0c741e183bb13255a1604e8325063a0bd417983c3167559fe1e58bae963b40bcb434a7fa05e126417b82f300862c748798a7f01d202f4b3f82690bd65a12b3fc325063a0f0c17a82f90566028402e81951a66348c87ac3bb2bad29fe192831d078640bc36f86d720be29fc87a8d3294ff417c24c8327064a0174166905f09320174192831d078659fc17a82f314fe2a041b88a82acff0c9418e83c30dbe1b5c15e8cc921eb0eecb3f4b1d864a0c741e1902f0932008458e82b321ea0bd4179890512065a261b88906a1eb116c192831d07860284074955d00ba34cc69181a30776251a58ed02f00860bdc87a849905e609a405680e90bd62c72b43c49916395a1624c80e9163b01746c24a63963a0284531568388224aa2b3ec2bd17b140be92d902f064a0c741e186df0dae0eecb3e967f8ebe5a02b3ed67f205e496c192831d078659ec24c80e9017a0eec36f86d705ea0bccb4180a12cf95a0e17a82f9032a575c695567fa05e0eec92d8325063a0f0cb3d832705ea0bcc03082cd19c20af4b3f8c0f180e2a0c1bb80a1168d5a0617a82f3156b2a5c54f8379156959fe192831d07861b7c36b82f505e659f63af8bf6acef32f41478d74aa17328c1478d6296670bd41798baf16660284537525994de093c54b4b5985ea0bcc5418bd9181e306460380a10ce20ddc5ac502facee34c46a592592cfa59ec026828f005e542c03f902f26e959de6a58045056659dab3ed25f191d59ee1eb804521e559e627091f4ac7b0904019963ca40700e49015365864a0ca417a82f9032a4d94aae567785ee0bcc2fb8268a7f30d849fc5675816e407443594f4ace720a42ad56718fc6326c2088d7a8fc7104c3f1566f8e9a157ab36d249195d4d5617982f926a9) (ReplayFast.packedGroup 6 0x21c69f4daf82f236ba1b2c2ed06c91a3623f868c823f011c08f567d8e821182b3bc0e702f652b404c8627097159c61f383e92cdb1354802566b836e2afa9a9c8f120864d4a603cc07219d36862388da121c90126024817109c24542b34c04f058e509a977d01d10aa4bbab2cc0f90372150c0df8196aca307348a1538588ee013c9c29434a1871aac35282b70bfa430ab1cd06310d533362db8cccac570264906928904b204a2b0ac14f012556feada8c82aa8f03840bd87d3887a1f4aaa2c285009a403aaa0c435223154e602e80d520bd36164368d8510d5546e017828f00fd542e1f491910abd32360228c8ca6a72064147840b26a64dd2a09c28f28254ec616393b0a9e7127c9bb92aaa9e3198496d54b9908e0054646539188e210449c85493856619daa39c0e32c29509620b82cca843183c94d940f8d4a105c8d0540ba0764fa6207951aa747119c9b6c437207d4da60719492a6ab0f4c018840f07ce0fa481d934309a213543fe8868a5ff10e481252c7881e4a1295ec3e10ac54ac621591f4a2470124891517388c645ca941c42d2189498621090c4a4b3120c9585251807e4982906c0172419492e01a9650a4031a8492551ef873e0eac11d4c8198fe31ec631cc7f1901317e6318c7b18fe317a631c7850f1a1dfc6314c818f32320263fc79f0f1231fa62fc7850efa317a63fc79518fd47663be878718b1472623690f491870af446188dea24710ac89151ad835e4af28b9c42b297144a60e8921520324d22891c4e1233d447e0e6859d0a62156c443889120a2407440088710176083c16d9484a1eb06dc950504d81da4bca1c3c02d070d40be8ed8673099e4a0a2e1c5c32459372e2a183d92a71368635b8d8da03a21ac52d4d858fd240748304d7b80c258426bcd22f24fd35b635f84b69ac716fc39a88609abf1adc23a84a09a97070c9a44d31837603848f84d2382164f12690c33b021e0c0268cc7170b7a47ba687cd0f1a32315c3c68c769a331e2c3d18c649a1f1e7c3ce878518b5050e0a08143019933f635b90452702128a67bc0cf07560332678c03d258e025a669c1bb254133460dd80e8999b119ca774cc18b5a508265ec48b096d32be02794f2993729cc53782db14d11fc63f8881b22e532563f488132c5620da647d3a32a8532261ce874a990701b42488404830f1fa40c34c0388d641925f7c0ed04821eac3f5941c94d709041b0803301da004497f91d482f3323c669817914d6021c5f780e101ae326cb3882f719a2300c6af8477009e0af46c688df202e4b525f7c46d05e6417c8328d5f19fa2fbc17f8d23036e06cc52a4a6b82f2334c647808708da29ac64d80e12542417c83281b71abe33f45f78d2294d701d4193831d05e60bdc6af9425054a0a3c40c8cd101ae320c5354819851e2062641c56705fe33f25acc03b20992a762a182f505f2320a161c5eb003105e66698ccd058605e417bc5eb05ee0bcc82f82b3253a02741344819809e53c20bcc17910311926212864890331ac440c86b90d6e1b7c1928dcb0cb2123c307952d224520666608b591032104c35c903b2622346240cc6b91af1032617982f900820322324c60f0c910b0e1618179810e0bcc17c804102f115a617b82f3008e099a2b3c46d01ae4192274c2b304c10b0e66684e90ace1f8c644832709d20c941678ccd19a6159c3f18c95010e1b7c17980d703ae417caa7877b1032127c436886b10de212c42a87bd07ce34c469082c32a86551c2b4810f153915a61e88cf7223e33c22b3c087064e159c06b93f68acf0f44644840b082632f464280c108ea194c6a584a10ace20dc8ec87c7116e17f405d869123fa15bc65745678ca615a43e688bb2b0a1a442fe85671a1d15a605c80bb009a15a4b364d4b8ca621b4439886b106e22ec80e95850d2202ec2fe85711a1f47f46574c899a1e32249008cbc9a1f352c6878ce89a9711d4a39886d10d6212c80e91c91592330a692c41324ce50c2274cccd192a334c60184e89a1f11dc0279182992b00c401a8c8889d333346698d0f063a0c9c15287e305e613a46b18d012a161af417f8bbe89d3334c33f8ccd010e0bcc238955b10d640741618c89192a1af447882ff1532035c64242c388e2556c436884b07ce0fa437b886f0f7a21ac42a83d1010e07fc02a94a32a864f64aa383450586232413884e9116640143d9824d070e056a687d46f19a5300e2478659064e0c9435e8c02919b0bdc17c83d911993336669808701c200e4236920320be419405581b71a421034a388d0f199934866b18d0117de3492666cd211999343e6878d2b8f8e23c2687c81310962b2467b8cf1057a09041b082aa99a7323c043849905e60be46c28cd3196a017467080392406366420682bd28161f1c4258ac91a1e06ec8264cd3991e3614018841309320bdc179805d19c211dc02782bd01721f1c3e4884b0f7a0fa4a0885cd050a0a3c8d68d6c991f0c9c1948c8f0166496c6698d0f1a5659ec235930100e534ae92d8cd31a96343a669cc8f24b60af4059808719a632d407092031aa6502c69587c701da35d63f4941c99a7496c64782bd08ee02cc0228327065201d4027802d01721f1c41480850fd259ec235807308320fbc26781b3010e0bd417c8d7519a634ac0ca955d03b614bcadf8dbc99a714dc669855a9aeb06dc9f48d2a9aa7))))) (q (q (q (ReplayFast.packedGroup 6 0x5e42b48327063a2f94152863105ee402c02e8d7c97cb36dc193832500c20afc01c80d5059e24048794bb78cda1df44f84b33882652922b4c179176e15a4654828f1ad20bdc6d745698ad2040c5db97150dae0c9c19286e517ce3364b8c8c33166635f46b484e509ae0b3cb8a8db705e60afc5f24be7864e0c94b8a80b305aa36dc1628bb70ad2040c36b86e505e636bc92f8b331afa13946b484d717cb2f74604866b049e30722b4cbb72e2a0c9c19281791a0e5c846548be505aa15a466c4be580c256ca2b4d7151b6e0b1468382f317ca15a46b48be7049e36bc5ea866d1b761d4c6064be797ca5c546db82c517c236bc3368c1f0ea636ea5f2d7151b6e0b1436f83250c5a36bc33586690eea36ec5f28be90efa2f9ab90c28f1ad215a42f58dae96b30bcc17c8b58ae3f016c23e82c5201d2edeb8a8327064a0c740bc8db71b760b3c15f83c5077a2edab8ed017284d5c6e409920aa2e7037c8b9571980ba30cc6be571788ee403ab8ac6c10d7a36ba555ca9b06e22aaab89c2bd19b15c46423801508362db4229866107de0fc426391baae1f0e6409c9080a9e7104ca79570d8b5216b47b6570b8b5a16a42cf8f80ae131aa43ba4b7587b60f5c2724a5f94be1bac5ba5707868e1ca2af8c03523ba135caf850498e86412214bc03d052d5c1615e948eae0700e405440cb87420e7c065570188ce02c2a79c47729e55bfe5f083e117b90a5e14b8244adfb00e487356fb873e0f2ab7cc1d119555b7e2d096de8cf7113c22e867aadef01ac0664b7f922a240416c88fa8e6715bc1cd873296d7253c0144ac1929200a2530c45516d5032e03080ca94bf1bbc37a8b7e94bb0d1c1378294824b0d3c0928ce720e64a743ae412595820f24112822d024a29741e48225045a08c452f855114c12b0656096f584620f22b79cd6d0c955bc6236867295832b041e456ef836206ac79056eda62a03a2561c1b103563c62560c125045a05c4851819f15822b0ab75c1b303563b1ab74c44d08a216522e3c5c7084a1862122c24504c95b9e38d871f0c8d59762f5864a988b1c741d18c44959b155c2aa8a089583155c2aa8ac095872984561855315991a161a3887a86b31a14802433186b251240468330ac57102cb2e4c0381ae300a467c0d5119d474e0bd91d2a68305ec9a0520da4be0ad28c0c099241a4604b1556e582f6019c213940282d710f40b556e38d420b3ab70c66108c14c6e888931b01a105ae0bf816aadbf562c0d7889110020832b6ec1af26115b6e15a8596adb3135c9ef50bb88ca1b0c85d56d7856609929c8c849159141562388031081e01549e3939110da21ac437884b10aa1ef41f393d900fe134409d834520aa13b2b6ac0e520bd430e07291728847016c23e90c282d305a421156d38072035405654bf839a49620a1c49700c246a4049809519ee050ca5f56d188ee2124426901d10aa21bc9a4942f0ada127212cc2592d0d5b3e3a08772ad9b0f4497856cb8d7e4e9ab64c2ff006658d6b1a81188f630bbc17887b0a09f125c82756c7a9e21182b62c42d08c640fab61c02f00f55b06361960aad7f405c15545c586c23c9a124c5c504915af61b08f18ac070d8479046e18da21b6c2fd45c9804e092437086db0b92580a8b1c48b22c612eab5dc24925f6171432056b5a0a2205ab59c3f71c715abe835836b01f2151c96e4d6d86560c7c15242b188ce29ecb598f8d0562385c0718a711f223c94a27819f01c6417c7b49685048235b4a508e849adb074415e91b285635abc53d96b31f1a119c02085312d6a3da4147802f2d763a149fa80d90916067c0dc8f252d0a0904008946b1006221c9ba85cd1ada0ac440b87ed23c206fc53e80d11efe0adc23c91f29adb19343298f930d7e35b4339859b2cdd5aee53d96b31f1a5abcb5a8f69005e0a3c240804f2d730af446f96b78482230c3e38805102609441b882aaad6b29ec82f929d01b2067c0dc8e851e4a2fb40e887c70fd25a148f056b3ac525abab58d46f1ed15abe53d8f90ad5b119c21b9432a6a700bc9a9560f88ce583a9adc54327260a0c0f7935aac1f038cb0754f588ee3614a7a55e189ee12340b885b524e210949248cd523fa14ac271860d0e5e1b9c95c85412bc15aae9a49381278d4e76425939ca9532db480984e7009a52a2b54c0d511995a9e9a8886cad4b5a7c29356a3886e4092b50c06302fd5a7e05092d1025949462179251031557f62da85432bf95a7615491d4ad370114b4cd4f108d6124c9a5569780aa4e42b4ac45f25095a4e23386acad2311946b6568f8d865352a9ec451269505ae04c809500ca05aa9a5c3d726964b6aa78c45329e14946073803f233e136c2dc817b22e6026492886352a795a362a3854523755a2e0198beea36747848d982aaad1316442c9854124015a1e1a69072ad0b0d847924c7f84b24b4263dcc5f18f631fc630521780ce107401f9217012a141431095e8ad0353ec9c092b49b870f4c02a84111b8559fe235947381aa50da81cc02f051e40e29ddc03f083a019c04b533388ce51ca62fc76318bd47663c491d89adb12246b648cd919a4cca388c5ef0e21011e02393baa31300b48c4556b8b5655aa9a8c3d326a133360728ccca62b036402e4d5381c2354a690c0f926291bee37d8d20860b0a7c18248cf9866233a0a6c063029955d606d95749a7f) (ReplayFast.packedGroup 6 0x1c8438f8400a97310dc46354b788ea1adc2fe8bda98ef31dc63c879518b540f6232903ca95f0c8c18f81fca9430d2c1a98266a937090416e904aa80f0b7422d802511f6028449e838106e626244ba93f1a55a41b29f4c43713c14f9e290809695270acc96890f1152627ba9d3c41326bb00c49ae538f9ada46aa91cc4131e3e48e4a52532b8e120c3a98ec28f005e48ba95ec0ed0a6e135c5648849109e406c3b0905127cd49ee23680e914e1482e238841126f147fe33c86770e9a1734a85516384e61a2c462515784de44de41c88dd276d048e0919486a25f0ef417147358eca469434984490bfa15d427395e88b7f1bcc39a85bf0d9d432623b9674a183213c426905110de4c742ac5047905220dc9c7855e9e4b167429895069e4721c4a8a4f1989262124b4a8f189e43019c21480969e3f013c23b80310826540a264c4c90b12152278ec487094e118278dcbed03a214ec0768187830e1f1a78cc40d10922134a03886f0b364f1a78bd1d522ae4772732c4870a7e11826fbc42b24ed358e3798d6283f333dc0fc4d1f88ca411a30bc0710c2e101268ec6bf0d552f6e15f94ae89870fb478b84c32a423c625a0d431200a550a261cf2117b639941f68f170086130c78d8b411bee103c01885eb056651bc82f8f2301b23c745f0c6b7294650c4142886d04ca204c9734bdb87da3c5c02184c31e362d046fb840f0062015447887c70f92204c3de807f050a3c842f582b328de09949738f2296830fb478b84c31e362d04071905f1e412d06aa08f191e3a54e42068e6511e2407443594311e4651bc79044c389860fb478b803d054253245a080d51cc92d0626183ed1e2e00f4150842900ce025c97c8f2301660b14aa08f191e4217ac159929d05a200645ed8ce72dfe552c8ff44c39e420fb478b946f1e46130c78e84750d6e37dc1f68f1720be32340748f19082650c43e2c87311761094adf44c387da3c5c2f58df708ca1b0c5ff8421090a582c78c93a70b3651bc79182b3253a036433a819f1cca1d34162923d05a21f1c5ed8be110524af21f6cf2116823c8c35e865909863c7424483ed1e36473c210860f080a522420b807105990fb65a08f2309863c742448f210d7a4ccc1f68b411e46130c78e8f210f8a37da68dd3e928211f1621b916320490fb65a08f2309863c742448f211a3e34743e28df7081e0fb478c47c596823c8c2618f1d09123c8435e933289873c845a08f2309863c6c8e794b925f20adc78c8df70826346c732804f28261f14a134d1b968254ac79144c39e42130c92d8f18898700dc2618e651a3637dc14790c92945346e5a08f23092e347c68e803900c24f5406a843d27e1130e206803708e20f4c7908b411e46196435e8d1b00b63c7c1f383e90ba2090447882bd0f8e1f2440288130f52216490582ab09860ff432b8d19226e230a78fc40d225d2d067908b41051e37dc92f8f190cfe3c7c73294a11e3a126c78d842901aa0a9a78fd0cf0f5e1f3478f88f11e353c7e5a0828f1bee10a478f86b7277e3c7278fc483219e204c45b87af10e6194c15f94af0d2217f4a5694ab1e3a123478f92c10ade357a5a0cb411e3a301e35b8c0697f32fe4867449b881a11d435b803707a2433cafc88150f5e213443983e70a96126a75fc6b72e3d2d067908b411bee497c78c80370cfe347c68e843b29421194361936901c6116424381f705a2433c1208815100e4dd412885cd05fe19cc75f90a920da52dc86083c907625a825a0cf2126561194a4d8f1b2d823c9435a8b4101b23992917c04f24f650421f6c4650bd210b41f683d70d8648bc26d962914b249fc9e78548a937526c35a8f24a9374cac79095091e32103c8b1805517d239949fac48b2a614cae0178f1d0d6e4caca518f1aa6573c747908c8d1e32104cadd5303a18a183ca8952038876038c233903ea2c70154147802f01b201fc9518e64a2ab0becaf8512f90925b4494284931e3d432635c8f248ad3118c2b45087808602aa6e4c10b02b6425c9944dc5874646826dac6ef097e22920a3c3ab028d0d461a887031b6a4b426ddc5410b1d057e09d815e9b331c0ca4d4cd983224362640c13b097e043c277908702b920ae37c824f10560a52633c4750d6600aa619c40b207d059e0b3806500c64caa0b3c093012a0a6c0b34c1f881e518260ec65308f621a2606c487225d2f962db94ee95174c0cb1590c88dc7317c6408c6684430884066456988560fc225dc5690d8612ea331c2cf2a9d16062d08446897715a454597150dc61b7c193832508ce0364167866322c62a2c2b480d909160c94b8a8327059e034425d801527ea064c36f86e50a9216042b4846722aa2a2a549c77d13e52a2e5f28a8a951f2a24547878715252f962b486c319c25c5419386e30c32480c2b486c3196a5c542b486c30d62303419286c317c930361628c0c951715a454586c319c12a2eb8a80c1151615a460e86c319693076b8a85690d621b0c606cc0d05c60ef46e44be5864e2f92606c325064e0c74194881d203a48f46e24c098a0a0fba545c5690d8652b46cc971501820c942b4843b064e0b5407194ad0dca0ca45428a8b07ee119c543943309f92fa61628483201d2f9618e83291b8915a62b48be90c7a2f925f4c1792e2a36dc2b482850d6233641628483201e013c02d8ca917cf480c6c74be5ae2a)) (q (ReplayFast.packedGroup 6 0x2b9e32c84891a392b962d4961e95c311e402d81cd016e2b7e95d914495bb00c4209947e959b43949c0943094bf0af474e495188362db24a7c1b71f0d249e29b93e323c11d6639c8758924b1ce490e48ad86a64232442c201276920c61a59290905f0ecc35882dd193520b64db879513691fd61a490a70e831bbc3944727868a4dc21acc27306b10c5609d8314832306441d393568dd700ec8c046dd844a40d236dc23307911a7e76785a91d8d1a6638c831b110613c2337d2d301a51626272814d02fe56ca2bfc111021a24922aac57f1b89129e49e8943049e253a252c71704e65c3a1cac22d2069027e1d1909f07920f1486b90ab219607fc119822d043a0c8419a90f1013e1ce42c48395094a1fd42538c2516b62c3408581391049129e38b84a7169a2d945708b3105d61bc43c982710e4e2344b8796e31689129e253888515fd129e09c882f0aaa30b2252cc4316c6155462743958b12027c3a087430da21b741d1909f2156432c1e4822d043a0f1419a83230466435c1ca84a52bee1a7c052866e894b1ce43b780e50e2e1b1433584a516722ca45bb8b5715d209c412785bd0df21f8445485d4894b0dec1bb8c38872b16241d190ab213e0f14190809f0e861d0439c86d121960f24116821d066a0c8c11990d707661a64afb8395094e20c21cac56521e207fc36d84a5092a1b1416a866b072a1bac1bd837716111bae575837915bd0e5617687170dd62cac1ca8139105a42044688729276e1bb45a9482d84e209cc59647e1827251ea375c6eb105a0ddc59346eb863209c4139882f17651b6e2b2871708c2009400d812916ea1bac36d827113120dec49e46eb926e2b3448e46db8db625ac1bd893a8db704e4416947b14be511234cc7410e861b4436e869f014a1dbc337c461237e009400d84fd02522dd42934589874642ac84f83c50642027c36d87430e8222b439c90cb079208b410e90f1066a08cc0ff90d70fc2162434f80a50dd611822c4c3a3213e435c85590cb079207fc119822d043a0f1419a90f10642027c36d87430e8222b43f086990e7257dc2b284ad0cde1bac230849505aa16245c88b07177912b636284ad0c8d22b634d93b90c320f6424684611e3a20c633786c48d330e8c84f90ab21960f24116821d21e20f1419a823303fe435c34c861b0fc11a66335809f0e721d0c86583c90d32039436246998d36029434c86eb92a20dec51e409f8746427c85590cb079208b410e90f1078a0cd411981ff21ae027c573458986ee0de45be409f8746427c85590cb079208b410e90f124021dd40528369078a0cd40ff90d70e2e027c2c490930c5e1bac5c18af3178e2ee45da827310611bae38b82710fea1bac61e8c2b1626304c03c82eb02720e64a4f46eb84e21c5c4568c2315fe30b403c81390dd6426439448ad90622b84442c383162920c61758139276e2094468810b2e1e2d12417c10b104b4edc84b815a8feb2e3459083831741162633f87f50b122e345cf8b9b16422bb4464824f115a209c691458984e21c5c33f8589189230ac5898c1311920bac09c882e8b1319fc2c48c2711921bb4ae845898cfe0bac4128588905f0e64418458984e21c5c33f8b0f15fa249c46483990d3222d42c48839027e2c2a412c2eb04e21c5c9db88d111565c3c4648c108feb1c5c5c18af3178e2ee45da86f105d609ccb87882e8d9b00dc9eb409f8746599c1d1909f21ae42ac86583c903fe08b41e2833524021dd41b48565043a43c433f8b1115ba029438e84bb056a027c3ae85df0d9a1a6401391410bde5282366c24b04e20e5417687170aca1c742c4904915e21ba42f786cd0fea04e484088250602042c5ae47f596320e0c57246cd960a0e541768717027220e418d88b5110a1fd430281d50d9a06142768b5095e309c438b88c9116a51ec09c813f1606232445588d106ee4edc5744add95e22b741bb8b3895bb0e54176871706ee2b74596813904e644da578cb2f15e22f045d9827310592c465888b1b06ee2e02588cb11166e0ddc592909316552cde5c78b1f21262c9e1bd8b949623232445588d116224dc45c94b1186ee4edc5944ae78eea1a6c1b4856524021f845738b9106ee2c9a573cae7166e0ddc5de4ae7960e2b9c1bb8b7a95cf2c441bb8ae696231c4c1ca82ed02720ddc8ab8b4a960f302c61b8b55160e09bc41647e1973a30a45888c4b16be2f1461f81390de2042c6e4815b0f261f8462688270e72424c180824f188d2e768788b9c84ff1a9413f86aa8bef11a42fb86769137226c2bc519f88ee361425050318cb21af435246c98a5a149439695e28bb316b4b0f45d7a47a0b14241930484af0ef412b44b98bae1b242ec432d806e4dd211dd605219d039e21c817b01ce16e41358099097212ec1969057233e08ec8189402a33f16e421c9676a1a30cec418432d8b7210e407384b902f6026486880e70b7210e40bd826b013212e425d832d0daa052c0bf814b03ca13f431394ac898f00fc8cf432d829616e421c80e7097212ec0bd809904d6494431d852d098e0cb427e84e503ca00ec0b3432d81ce4714272423b8b72544c25c832d04760e8c8689447098e18ec296544789fa511c2ca426b8e4209aaa89c45708a212caa67d4cf2909542e44b8f22997b037c65e55078d7a4eb2a81c6c31c0553be36184b8a9933cf42078f468e3f) (q (ReplayFast.packedGroup 6 0x2196071802110ca10ec59a4af1a5d2278a432c0470792038c578886505630ac476e4af1a89e011c1e48af105fe038c00d80210876024c09189bf15e70eec7c84af1808e0f2407188651ed124160ad83d71f9a2414071804715e124160ad83d71f9a241474f80d9008e0f5c578cf7507922192482c3d71c62011c1eb8f75120a3bdc0aa83d91f8a01540ad8fcd235a2bc47e94905808e0f5c7ba83d91f8a11f422d8905272606fc8e687cb06c62bcc7e98aff8b42522a579c15b07ae2bc47e6490587ae241479f4af1ac523f5a482c3d907ae3f140238f750ed3352c3e387e927f10fb641493fc8633264c1b8898e82b7011c18c8f91008e0f5c18c8f7507b23dfc238815b0d62113c00d84552ab621ac80e83c911e23a141f68e1701aa5b4c88e80ab120e19b466c891906ea24121f6c04707b20c647bf847107ae3dd40ad86b12ab621bc3de83ed0062015481d807f1ed20a14581415b82b61da4023815b15e63a141eb8f7507b23dfc2388af1122a556c06a886f1c2e1ef481d88191ed12bce02383d71eea0f647bf847107da117422a955b10d6407494290e51f252bc60238f9102b61da249ec5ab233d1da602383c9077627b20adc15b06320fb602383d707b23dfc2068f748633011c0ecc3c90776241c0d889470142264a0adc04707ae056c7ba83c91279056e02383d903b23dfc7f583ed0ed2056a0ecc31903b20fb602386b707920fb449ec3bb0ed2264a40cc45d089e17aca4943edad623e4a18cc31903b21da402383c90496117440c85cd2de20fb40508909120e10f4a038d6d2d0e22e4481837112090fb6023845b004a4ab4836968507da06ac4a248198482011c825949b051e278421e8e168ed3011c1e483bb120e02840d8894683b311c435b8499008e117422a81d8863311c435b80470932117422a815b03b33e4402e90011d764de4942886a82b7011c22e844f0cee0f242e6949b1325011e22e844f08aa0f64578804702b60c640ec80d701c23ac47548de108e220643b486b71d7a3aeca378e9320760a3c3dd87b90f7a4d74425885510de1734a349461278e48d42fe80a1082e1aa42a990b112791da602380d707b22bc40ad831903b23aa475880e11bc200c43b44819808e035c1ec8af102b60c640ec8ea91d6203846f080310d621da6a518285051e3a4c5818eba86330384b0341d982b62c1457f804708ba113c00d8455004a03840ec831900b6206457980311e3e0fa41f385cd0ed23eec35e9235250a02843dc934509ae3baa3b4c03108ba113c013801b05661da491c4af39c9e51bc7124819808e0384726831903b2056c5828aff08ba11540188819282252943dc86b1250a400240cc0311e3e0f9c1f486f700b611dc14590052a8621743e788de8633076457f83d91f523fb4a378fea83b3056c01b81d910320c620ecc047160a056c01b80e115fe117422a81d91c9a400414794d31a3507660ec815b006e011c0708aff1032393a0ecc15b006e011c070845d08b6113c00d8455004a1af494284230f72212481d83e907ce173426796f1246a1ce4050908f03b204c45794b0595fe056c0238af108ba11541ec8fe11ff203847218031160a3ec41478ff70d7a346a582caf128de3fda57fc15b15e22bfc018931d247a48bc80e828510d650c47d88ff71607009c00d85eb2dad2bfe241815b008e2bc418c90e5203a21ac57e80e11c852bf635b955a929f003412848e58b3a5aaa0adc15b15e20f5c7e683d91f8a11c402380d71d3e016c46f8fd70f8e4a743f4819f036e06ec79f8ef701da14dc89c415b87b20f5c7e28af11f9a011c7cf80d701c23a7c71884112a01011e57881ff089e0f5c00d802107b2011c7e6906501563c244a78f5115da0ba4b03404787ae0084023815b05d238c20adc047089e00840ad90651bea0ba60bd843d2805056e081815b008e113c00d80ab036e0ba45794827850a053c04847b189ae506a18cc44f07ae0f6471d8fc521ea334c09acf4915da3c02023c15b089e006c1ec83190062011c83280ab1e02067c0db92bd1e91011e18c803102b624241e7847100aa011c48a90ad0136528c64793d70c7221ac437887505261c5c2de86f7122e21543de87b129d64f64a1488d111a604ec4558db510f614e446440478632056c35886b7104e011c018845d089e006c22a906501563c54775819f036e0a3c81d8ecf1a361ee429b8361048251ac7314047808e417c78940478496056c48481ff02e223d409a88fb0526011a413c6b70632056c413824b0206015401883d707b6135c564890b1092214c27288550f861ba4385954300fe35ac48848278632056c227801b0b1a02ac0db8aed1e651636988903a8633113c1eb801b07b23f1483280ab1dee06dc0168f3f01da3f5c82f8f9f062f09041478dc282b72bc41eb83d915fa581c7e284111c6104d631b863f0c5618f448889171226245433e83490d6e234446d88ab0f66231418c815a808f23d408183db004a0f640238aff122e1cac46888d311b6239441387b3278a539c0ad8903121a04d418b813905e61c8428084fd11f245042b2858d0e621dac48d4aff91f61cbc31c891516fe0b74948890695fb006c010922895e316e45784af39bea381c576c1a715d92bc6227845501ca4352576c03525790dee4a389cf06f627c2575c4950a825b82574c1db0331) (ReplayFast.packedGroup 6 0x4d841cf9291213e0cd41aa88b9060228dc518878514650c061eb83db049e1be425c88a911321ed446983010206206443289058e0e139245cc9c713921e144e648659422283c3c28a149033043c39489348f2f08941428671019e0f741eb801b004a0f641d187392012427c1e283a706aa4874097881905b228c44e389330f2e283a40cc01b004a04bc1eb89b1134e248c4d68797849e2cda067c67b019e264a34ec0270036488a1bdc3dd07b21a7480340cf8cf6089415980cf13da0b644d489070142251c1bd89bf0f2e0e0c4f8479788b60f5c012867124d64ab44f489cf049e17121bdc04725a22c9458d40cf8cf6011c067837b137d033e33689f108aa1af4067837907060b444e789472b2e028466c96f686f719ec33689f1008e2a4c8c9837a8de71bcc58d863313fd1bce317862d16511a0e4828a028cf70ef402346798cf2292c3c78a2a8cf31e6c3c18a2c8ba72ddc52387a1145513a600d802120f10e9e013801b09d1089602383bd04490b6e63f8796844b089416d8992861f0d249b842db844a25dc187804707ae11541ec866d13da0b6c57989f30c7e18a43c589e1206227ac4f386830a123f0c1fb89e485b70894187897704b226fc33889e90df20b6c1ee83d707b21c7480483ad0e7227ac9d585bd0ba6226446993b713de1bf48a0962916b90c3e16d8225008e0c3c33c83a716361af4318863d0c4e2ca4595881913de22e44f489f10cf6537c37985bd0f2625742b285d313ce228c2c18bbb13ca0fdc09f84f09033011c112830f074e219433c891f103225c65248783148d247e16d830f008e08941d38b1b0d7a2d7a187c2db044a011c1ee83d912ee26245968b530f321e6c804898512fe260c35e86390c5a2cfca6f89791302256c2b285830de616f44be85d307ee04fc4518bbb09e10b6e112804707ae008422a830f12ee25c416d898916a61e643cd898512fe1af459f891e85b70894187897712e2264416d898493230c3c336896e923f034c59a48b993de2bcc4f98bb713d920663ca8789149619b452246d9875e0b4a33dc04713e227bc3be879313e62cfc4f3430f844a011c18786790cf60ef406743a788ba113c31d86350ce5033e1eb802108aa27c44d48b35019e02841bd8b07152626fa187c047044a0f5c0108455061e0bd487888b90e7e0cbc1d3914101a61bf457983bd13da26a44f986bd0c4e297c34589ea861f0c3c02382252d0e0cac1de8b1086570c644c8430f853e0a6415085eb008e113c1eb80270036008422a832b05662c3405680b105ee09a4384830f03765c3484780e90db2034c97285bb13311a1e4aa879f12a50cae2f5845d089e548a112c45d08b6113c1ed868706a60cac1e283c9065e0c941d1839d0e96176c339863d2a46113c0108d6d25420894a01467b88ba113c22a86bd0d521884339467988ba113c33c86310cf50cae343835306560f123cbc45d089e18ec31a86768657008422a839f07460e84069879710320d4c19583c900420ba4152479787ae1af43368627133a26945ab898c8d0f0f741ec87970d0e1af41e2832b0c322d6a343c91f13161e5c1eb802108aa26141e2839f07424d844b880d30d0e297a5aec1791af9247e85087978f2e011c18f8357130e0f2448f89850f0a1e744c5897f0b6a4eaa48fc44f00361af433682d313161e1c056823312fd1e5e02383dd07b226243cb86bd16ba261c3be8793131625fc1d18775167e1d144ad897505da4284190833506aa0d2c30c891f12e6260c9db88d1094a0b3c4b84b5d808e1e5c311835716b60f123cbc989130a1e443bf8797130e262c4bf835716ba42325bbc7950f3628a25b2c02108aa033c10e80d296c726dc4dc877d13692d7e1d6915296bb08cc47d4b5b93060f5c0108455073e0e8c1d08971131629840698b578d16297a5aac32120b92d4e4c4878313152d4613a9708969b16cc1b44b4b8e3a1ce48a04b3988ba115445683532df61aba59bc10f1dbd2cd615f8a5e905b20b44d44b2d965a2622597c52301212cae5958a3c965b25dc3ca8986965728ec3ca89ea96532784500879514052c9e5798a4514821e244f64b25808e423c968873915e52c864c2824f138d2c6e4328a4314821e544f64b15962a28a45158791144d2c5658a8a430f3a291a58ac7970f262902579caf30f1a1e7c5244b0b96161e343cc8a4a961729143c18a4295e727cc3c289ee920b01e449b486590ca27c43c889ee90cb1e7c3cc8a46879f1e7c51442b18e1e139213bc3532df5076680e88552c19056e0d88ae0820f09dc30c408192261a0c48d404782b6020402381d91f0d0206023808107922c2a040caf310ca241402383cf07b22c5415983bb1efe385c1588f6900aa00c4207828f05fe0904128880310161e9c3e088510102041c1f34b1595e62194227801b015a036458a86c3133e0b6c16e898d12de09d458ccd6d05992c565798b0d8d862062585c993161a2bcc36189ed1032117422a90f1161626fc589897705b2241c4d480d905a20e948694b13ad0e0d3412f96f09623464c587c9cf128e0dec1bb8259137d2c364e78993008e116c01289070142251c0cd81b12d092c2e8c98b0788b600944a3838327e227c2579c86507b22414583804715e60f249f44af3808e2bca584c7c7273a1f22583cfeb081e3932582c70f06252196432845526d1)))) (q (q (ReplayFast.packedGroup 6 0x27d44fd892b13ee27444fe833f04e21bd409d8719097e0bb41c7835e863704840238799019e0e0c4a44121808e1e641d983dd07b618d437f861d0a4218b45858a0f130a24cc51c850920ea0cfc38b82711436276425f813b05da0e3c18d888309de0fdc37940d387021e540238799019e034c4d985150afe0484585851d0c5a297a090c0470f32033c22e84550a12179c59f81210e6214744d6861d0c5a1aa24d6c67f135a27fc4bc89f513f627dc4e8869b0dea12fc17689b19a3227f24d6c9ad07c226c416b8980935b26b416b897a8aff147431d857f13fd297e5028a3707c228524d9c0470f3626ca069c3810f2a011c3cd80d31367276c4d7863b05ae25fa069c38101a61e540238799136614545078a5f146218d416b898494bf011c3cc80cf07c2252628e89fe81a70e043ca80cf004e006c01080250a3a034c4a4862d16d60f8428a894a81a70e043ca851d004211540698a5f160e18ec5494b07932a02844844a938a2a033c549890b07c218b44884a938a3a12bc5494af38c5a145455fc99b07c2265a549c01b00424f9c074495f92ca0f844af4a5f845224041c08795045218ec16b88fa936f27f431389788f2b011c3ca8955008e1e5448b80a1134104861d7812093230f84511457f819e18d431d838394620f8450742b187ae0f6c15841118afe270c085892c819f011c1eb80cf0222260c1c180a316150e0e4c181110706033c02383d713e627c43bf80a313d9206633c89f313e21e044f34759923227cc3c589ec8aaf006c0128521103104461c18557022219ae45c89f08aaf264406787588223264433580cf008e0f5c52f851b02221e640518557141d0446335819f003626dc012899114be146c09880cf07ae272c50981111de5297e4db866b033e033c1eb801b004a04a452f89371396042c7794a5f8cd6067c4db801b004a04a4067804707ae1e640518ef3138e042c49949b7932219ac1ed83dd0e0641d40238753136d27ae2a98a2a93b7276c52187a31455276e3cc879b144d26764ce91949323260c1c18991008d26de1b989dc9353116c012819b0bce065a4b8c9710f2a1e2452549a58e3a1ce425d9140923324643d1878d14590f3e4d283cf144d26963d187a1148126764ce8a2d0f1228a24cec7a10f1e292248cca450f1e289a335c383019e19ac45c875d13e122e63a980468cd722e4067804707ae24643cc879b07823dc43358a27045224524ccc3f70a1228624c8c0cf07ae028c58d4919819e1d7445c89a3014224624c6c635131218b416e8a429307033c3ae48d387ba0f5c2fd86352a9922e61c180cf008e251c45c895511a61e6c3c789570eb22562469c8d3128622e44aa894d0a42009400d851512d304ac6cc48d3929a22e44aa80cf07ae006c1ed802505f6234c48e812912d2255c37e84e51296043c77949698706251c067804707ae1e64051895291a722e4290895491730e0c4a380cf008e1e543ae89568973113c00d80aa87070f2425c88b9070619ac06780470eba1d4c5218a2b0f16292a45cc66b019e011c3ae8b14904b0cf4087882487070f2406787590706089c33dc0470ea624621c1c66b008e033c227845511a612dc1eb89690cf61e5c84f8047019e113c22a866b11a612dc1eb89690cf60e0c00d802502520d5445c49698cd62454469c383079219ac067845b07ae08748f6908b11a6254c4ec8967030a3cea48fc7871481234e1e483830036009411688d3025122e633588b891a70f2433580cf008e0f5c00d8abf213e1e5c33d4383819e1d741c148b98f2e0f121c1c0470cd62c546cc83830792011c3358b1506ae033c22e83d70036115455f90d725221aac33d48998aa6284a432c70116e9206628a812a8f6b26643ce89a08f2f117422a8777873e586234ec437181919ee7e486b31fa919ae06783d7014518ce4ed8969126a061410084c28973113c00d84b88bcf161c3bb432f80360094094851702610c061cf918b2df508961128301145a1df451543018f0e1e4c5254225948e29243c08a288443008422a82330441033e33d85e706021af4067804707ae0f24112834b078a4a441d18b65166a2d8a112c0cf0cf60c0425d82250c66117422d83db065e0e8c1ce874b0bb518ce34e8301044a19ac0678b550d7a0f5c16a86328d3b0c040678b5507921af43cb4225844a0a141d383010d7a0f741ec80cf16aa18641e4867b0bce1b0c023864708161a743cbc10916c91a761eb83d905a22cd44d889a7136e26d412787931f2a3e5c7ce8e8700b633f233dc5e706021b0c35e86b1019e19ec1128285008e0f741eb83d90cda19a434e94e52c7e3e5c7ce8b550c32191c20593a110e643bc1fc45e786021af406783d706ae179c33683c925222d94319cb351319179e180871b0976179c39691408bcf1ed40674301819e117422783d708aa0c04339879706ae18cc2f3832516ba54341e545e788ba113c18086730bce1e5c067871b22821ed61ab845d08b6435c64483c48f2f0c043cb43839486271c1c189528f2f033c0238b150df3113c00d83c90973429411980aa8603033c227801b06020f24058822701590c060678225050a011c22e83dd07ae11541ec867107922d54180835721ae4a445b286ab0c322cd432289b3137214743c589ae8603033c5aa8225050a19c402383dd08aa0f6432187970c32) (q (ReplayFast.packedGroup 6 0x1c7439c83a30ece08c45678295122a07ec3ce86e70dfa245a14ac67f0cf61ce438e83dd07b612ec34d86e712261c1437e87091222245c48188c92baa4eda118c67b0102408447c93d3121a04fc1d193ab0aca1ce438e822107ba0f6c0fd86e70dfa1a1448b41fb863a0f12040c0cf008e088414284cf08ba11541ec891b0f2e243c0fd89150f0a245c29089310a3a142447a83911212243403c861d0d4a244c04096b283f7133c3cb890f019e088433d83dd07ae23ec48b834703f61c1433485fb0c5e186c125890912261e6413888d111b222ac4078295081e01e430488f50d160d5411896fb120107ee2678797121e033c488839103f6240437791630c4a244a377c4cf11f6245c45588d10e825bd447a41fb899e23ec48b82210dde0a141cf883120fa240c38688f50df607ec93448fb819e18b428e83908f2f033c02387870f16245c48a862d0c720e42110c4cf0cf623ec110876712361e5c48a8047019e1e1448b863f0c6a0e423cbc631019e18f41c8422191f61e5c313863b1672011c48b90ab123629843c390bd0442243a3cbc8fb099e19ec22e84550f2e1a94310862b0722260a3cbc79706a619ec22e802108aa4eac06783cb271242f435486210c560e424a6c94d0ade256a4a6c5650ad6052c4be454d8a9a20da4a4d0a104111c3647d8903049e244227ec3dd07b60bcc386410787ba0f64083414b87b60f640a584fc8cd70d241a089ee81a7034c335420991720824525493180360084597809491a715b451047598b361d6237fc6ff11a524b6018943e91ef0f6c73248dd87a63072416c71d2091206623695228f6f0d24a7346a18f1a1a82399c7810e651d061a487408f3717c49d94217842e53123ccc6ef2e0d171e13d85c68f2b1224b65477f808256323bcc0e52d25131e21784c68c2f123c30b476787460b4a3a5c85326a9110622093428e8b11b48174105900e041203bc00100ed05be0b791708e2711fc91d46f3a03657ca350c6b118c502260d780888d0700b499a453988fe14e233cc1a1229d181e0d895808bcf28dc524898b06aa0d2c49c89cd061e01e412788d90c8e203c1bd8a5d1371174eb1f896e8723244448483e112150c564c88a08845707442614225844a08ac11988f6844b009c00d8021004a25341138ace8413034c02387630412089418a877d13de0f24119891687030e84b2d435f84660f2a18ac20901a627c402387630df20892104c763008e082418a83810a2a0e441af85d31396033c284851d0a42287c501893707c20cec51a86350c3a26241e38a3c86bf1454179835e8ba7011c3bf8315070214541c880cf138e142428e8521143627fc4998383067618d430e898514720f1e03c83f719010e46509877f141d0e061c0877f0f02289a1c0ca430f1628aa18ac6390c5a0c5451a8763019e116c00d802108aa0f6450183e114260e04311863b0a36140c5158a3d1312025c3418a1f0b1e15ac1fb8e34862b18b425d82090ec6011c3c08315144614541af85210c5a271428e89fb0a2a282c00d8021004a0f64498812f021e188c31d8a2f012e260403c89991bd50c5631c80470f021d8c38a845b0036008422a83d9062a0cfc1c08a090a36140c497863b142e163c311897f012e04ec5128079068a0fdc1388607194238d445a876710710e0625d82090ec614541af85210a2a270c1c0824f07210e0628a8509140e18b41c083918c7625ea1c0c92d004e006c01083d9050a01e413380971c360fdc3118a0c867f27e428a89f4862b011c3c084bb04120d5c3b180cf099e0f844fc862313fa0d7c4e083150a1227da18ac0470f02033c1f089f9067e0c54b7a892a86bf1c6c22e845b00360094290870322821d2c1ce83c712d10cfe45a9163252226aa18ac7e5062a0c6e0ff83c884131d8c06980cf008e27c440c877f0a2a27b44f1862d0a3a27a41f089e081a7033c02383b301a61d8c3c1881912e22c2c28e85150c5a280c090ca1307c228d2069c0d31496011c09083b3148e0d0c1048a350dda0cfcae8831a867f034c52580470242174c1d98a470686082451a835f1652141c50f86ed0e262cfc1d4896b13ba0e44176813f0f6e011c58d833f0c7a2cb21afca47019e011c1f08a1326e2234446e88ab17760c6c59f896b075227741af84ff143d0d7e389813f28f6011c1ee83d904da1864595827307ee20b4278856529bd0c6e58d867f0d421a6c4168b2b04e62312104c35f008e0ecc09080d314962c6c30d8b2b0ba6291c1a1820906362cb419f8b29075a1a849008779167e1d142b2858312d6277450f839105da0fdc09f869886bf011c1d9812106362cb416b882c867f2c6c138826f16560dec416431b808e18c458d42098242011c1d9862f16350486069898d01a6033c0238a35024208244ed412181a628d406781211456082628e8a0307c21454509412181a6292c3118a3d146a033c1ee83db0c7618e44c48a0307c2284c28d8701126e41d410489dd04e21c5c1c782ed0a3624dc1a080790a06287c09d902d02bd034e023879b01a6048433c89db24021d141ba89d48243034c1c08795019e1454090831b0a3a0dec52f8509075a1a849008b3f0ef21cc43a285650a4218ec1af895f0722179c4bd8a0d125a281c19f89d28bcf0f844c08a2f126228644eb833f867e09c42bfc13b07ee0bb434c435f92f2) (ReplayFast.packedGroup 6 0xc3c46888ab02b20d4c3138381144a458c4d74159861e236c3d9897f00f20c6c0ac4205808e0884081893913be0d2418782ed11a2236c3d984a51316179c03c8159040a07fc85944a592720d4c3138a3f070226e4252896d074244821c0c08100360094b7d8831044e04a2110c60914920884522410783f6041c1c085fb933a011a1c0c081070213c611683c88703096c1a3870707b60f5c27283470036008404b82a129ca020401290cb0251041e03a858304b60d1c383827703f6020422d83d707b6008422a84e509fe145c08188cb20e2041c3138047068608cc1af83810b750d0e33d8343149224d450e8a3b0cd604ec1fb85bd02ba1f7c4558bbb0c061d9427843438dda0d0c3c48729144217ec49c467b93de2794494813b0692429c187410780420d1c12d83d70e0e0f6c27288cb03f6020422e8455020e1aac33d8b27008d19ee11996fa8b0707ec5198583008d17ee46d813b0f6605722c1ca370f121e1c4f486f9144515ae2b58a2d11a625b22b5c58312c615ac4b045838ade15cc50b44fd946e28642b98964840b28b449c820512d90f1629895f886a30f84503434783f6082212dc27703f6297c1a3808104b62bc402387870db60c5212dc789008d041e32581070c8107ee27e825b06a207ec04080d3078a0e8c1af45578fc657fa27ec35103f60d6a102c34904090f1606983530c950ece1d9840f081a38fa1d9ce3708263f721c9c08106be034a0fdc739243a011c0fd825b06a209dc1c1879f068d0cf61e7804683f71c7439c838d04b609dc0fd833d138a0f8449289c2871b0f741ed876683f7096c1a389ef07220e8c0fd433d8e72096c1a88277067a0e441c18af10746011c3ce831520ce41f4294433d867a1bc436b8325063a0d4413b8047078a155a12dc351071a0cfc18e832504b60e4c1e289ec87270e3419f83510e720c94227845507262d34258439387660cfc1928739008e0da41e783c10b6a34fa12dc25b07261e7c0234393872609dc1a8825b071a0cfc38e873909fa1c144df86f1067a011c2abc3250e720f5c1ed83cf06d240842c1856512ba279409f872910f6234446d89e317761ecc27884e50a2e103c081815d12510e4e1c6833f064a0c741a8808106be0e4c023425b871a0cfc192831d06a20204520804704b627bc1af839284b71c141ee83d705ba261c12d89a08727113c22a84b11b5e19c43da438d871a1be4069408d811a53721c6c35106b72c54023435186a20d6c25d833f0102027c45c89a286b70d4445c8081013e268c0408351013e12ec13b8391157d0d4625d80d307220cfc13b835107c242744cb4351a13a266a19fc70516950a5625d838c84ef0cfc25d829504ee0d441ad838d8bf6034a1adc277052a27844fc86fb14010d464f089f9140a1e3c023433f852a278413b89f90e1a27fa14ac27713f20204398833f07460e541a889ff03f60a521a8c4bb16961c1c37e852c867f1cc413b89f907ba009c1ed8a05067e12ec023878714021c6c31d862d0dfa1b9c39f835b213a0d421adc9d113820204013801b00420094865837715810cfe502827713f2155c4ff42959696011c37e879d140109de1c989ff04ee280414a8a050f0a011a14ac39313fe19ec13b8a010102011c3cf89e1046622b213bc3930b3609dc50288b90a2a0cfc50185210e1109de33d862913fa1c5c1ad839313fe020445c8a030a4224ac02386350a121e344fd89f713c204ec1198277052a0f2c4d589c1071a09cc8b182eb21a119ee33d87319172280a33dc67b140225e41c989ff0b36020429080470a2a0cfc3848a050f1a278411983572df60b644d54709808e24ac37e89ff089e006c5a582f3064a48944e093ab0d72043c34e8d068cf70e4c391864b072627fc040804711721e7c3c28a0313c22814382823307462d2c30fc31d07950e4e1c987091402020425780471172280c33d89950cda1b14323869b0c3d1c264bc8081095e166c3168509067e27ec4fb86f7097e22e450187090cda2652384c8b914061c6c25d83dd07b61bf4373873f13a20bb4398862d13f61b1433f862313610e4e1c9863b14010e4e04084af1172280c33d89fb07261bb445c8a03008e0a144db83430f121ca450288d1277a22ac4d58273118a19fc4ca866d0d8919ee04084bb0e0a011c5a5861f940a1e241c9c6db13c10d1e1c98a1081030d1c040439394020f845194081808e0e4c040867b003600943848907122a240c3c5879f2042245c47c85150dfa14844858b4b11ea04bc192810f04064eac2da8cf284b7096c30f47098cf60bcc3848b4b0f151e5e1fb8e328f17011c0408907122a1e3448d476785e61c2437347598e7258b2386c7a3008d1bee3d0804687271bec023438f87260e3c4ef46fb81021c3448386fb121d0f3e1e789e713de1e744f6470d8cf61bf4386890e8e831d6448c89e68e1b0204483867b0f461e3c48a89a512351bee3d089168ddf1b0c3ae468b93ca15ac4f944b9929a262a040c08109711a1618e832507951826304878b0f0a28a2304c91f144d17ee37e8b4a810302041e445578f16011a040c34701010e463838b4a86ab103c71e40818cf6067c040890b044a2454023878b243a1ce448d43478cf6427447e4295a14642942ab423197762302110c7850f3a28b2040c2210cf60f74013801b07b6008401280470102))) (q (ReplayFast.packedGroup 6 0x147c0a586bd21521b642c8414b8102011c1e783a30729048619f867102f232a4147896e82171c7439c838d00360094097810b067e19c40bc8d07132e263c08789208217042c38e8739071a174c3368121008e1ae45908a308243042c38e8739071a174c3368025003604bc040845b0692129c0888d0722825bac37e8047032e26a41e7821d0791042e012871d0e720e3400d812f074e1d8c010840b0e9a0204023810b1dc6135c0d983bd1296432c4f1410b87b2042c770907f077a11c424e86b910e6224c3d2410d887a0082085c4d7159216a486040db82f235a2010c10d020e1bf438d812104ee02041ec802122821cfc06d810b0b6a148428a821f0a120d540a5862d12be297c27e857306a1052e01283d904ee064400d81070a2a04ac09085b506aa0204119821f08b6066cb03845d08aa0b6c187861d0c6a1a940a58a4512662614507876502bd052e1ec86350c3a142428a96071b32052a0afc0792a69052e088814b1272262c51089f3147e28544e68341078d052e3b2878d1d9a25740c289ce8217116c01281070dfa1c6c01091410e7e0f6413b80db0322066cb038121010211741eb801b08aa042c1aa814b0e822464116821d0ad6140c09590a302be04442cf89d5062a28b44b1861d0eca06146f186a52991057e040893b044a15bc4ac414b84ee0f641aa96070322048408380810c7618b4311814b043a15ac281895f14be15bc18a414b829608e4288856a829707fc040821b029607ec4978a1713aa28944bf8a2d00f20d1438c813b02be0bb41cb8271205907ee1ec85a309721a2c3c78939144228fc03c87968217041c13b808108b611546dd85950a0608743a0862d03f5036e04080e102410086090810704ee02041ec85570322036c5ac817b09760c9c19282f308ba006c0108455012e18a435282d50182248c4a089a702f2042c683410d820e043437e812104ee020422e845507b22d2c19283270976155c16980db09d218a482d4191820e043437e812104ee020400d802107b2089c1118229008e064431a862d012e1d042ab8b4a8323011c0908081045208541118227020e043437e827708b6006c010845507b2064404b8557169616541aa856b0a0607ee18a820515e1064602381070dfa09dc22d84550c761d045a5832527561644281837a821b034c22d802502420204113821d032e08cc11681070e3609dc1ee83d707b6008422a83d9117208244ab8a2b12d60e8c0c882f30e0641d44ee8185021a140c2c48a1f0b2215b41aa410d917224dc4ab801b004a04ac509810d0d3d06465158957020e006c012812910ca2262090c10704d60f241a381070dfa1174227819102421ce414a8756824306440838121008e006c010825b0c76025c08380470322096c31d862303f5096e18c810683f706441a38277020e19140fd8af3063507ee083834707b209dc22d84550a2a140c2c783550ad60204061c0e9018646120c8c1fb068e0484023810704ee18d4316861d04b61d0428a819084b71bf41318b4a83231cbc02387410a12116c22a80470e8216ec2cc81910aca1bf438d801b004a1d6c3ae86df04b604bc0de81e903de0ccc1368993071e0bac3c6898513b2286c51c8933068a15fa175ca3f139a24e4510898b05d60ce409d83f70d310d1e08383c907020d1c338875c8703011c28a921d0e7242743a043478792011c13b83bd15e10486023810704ee146c09083470a4209ac338866d07920dee18a8af10f460e0a1a3c3c9068d0d561aa840d082638d21aac3551fb50d1e083851b008e034c37e852104c62d2c18d862d0e81098e69f83c1132504860fd8263069204841bd83468243041c28d88b90e3609dc1ee83db0d0a52d437386ff0dfa04821bdc10701a61bf46d78b4a869302840404263820e1b7c36883471696098a1a3c1070a42146c023831b0c5a0d0e1e487408637011c13b8a5f062a1e3c1e48af086331d0428a82db84ee2bc41c1878d14bd07ee16d875d020e0b6c37e81fb0e360f741ed831b0dce0f2418c873f0cda2cea18dc04708b61a140bc8d3f2aba349c1e081a3128d0c66023810705b61bf40fd871b04ee116c1ee801b07b600941ec86e716961cfc0cd83c90e82148428a8129061e46bc088840d03563b12187c953128e1e344ac42db820e09ae104826391ce034a0fdc10703f60204b76825ba5a20b6c58142058f1e297a0fdc01b089e02c4083802103f631fc04b41fb820e05d46cc41f385ba264a083c1fb020e011c11081f30101041e08381fb041219a43ae415992b225543c48946820f041c0fd8081089e11540ac84b1008e07ce0f98233164d07ce02381f187922c9a0acc6ef0411041e0fd81590bf60d1c0ac81fb0102113c00d8047164e041c114909d0161041e0fd8159008e2c9c12d83d7068e1c1c1ed84e504ee041c28b84ff0b06133c2dd81f10c8e0dec04080e900ba19b48c241f188b611542cc81bf164e12ec08183d90e9a0204313834301d2104c20781f303e2017488a8f771e82364c131866d034a249cb43831882b31be404084f104ee160c12d83470e0e07ec1ee83d7004e006c1ed826b09ca040c023822109761b9c39f8159126a0814323898706f601e41a289b504de20ac4e4909d04ca5392102c081089e006c1a9862707022984362866d219602c20acc0470442040c1028787125e) (q (ReplayFast.packedGroup 6 0x504a8f86b704410896425939b26a108860fd951f043f1ae47c9414183f601d424c814101d2417c7ae9573043700c410e41418282000c018802d1eba3dcc768929d0372532c261414183f605041598f5d2ae608720a0c1fb082205047ae8f73008617ac5f0414183f611b402a84710822021c24c821b043a1ac433b9397248e19d432e874d2ae64a740cf821f050a0a7c14c807f0f761ee43de88291096215443783e927b2557ca8a84e70b360504841910525c9087e8478018843b11c42089419294642b49eb8c8f10d621bc37b84d70b7a21543de85d527b224b4454813b068a589210dc5cd0bd655cc856421788e21044a0c90ad27ae323c435886f0dee16f413888550f7a17548029565125a228c09d823084130b1cb8e91e883f707ec2098f6b24b63dea0fdc1fb1ef5081e36a8548840b11ac022843125b6402c3a192c483f7081492d8f6b03f61ae47bf41fb80361af4236865903f63d7c147802f1a7234d4a528e7b092e413c297820726ba1734b7893cf041211cc7bc92af09860dbc0d5836122ce2aa2104c241051e4d742e885cf07a200bc366849f09a221b4439886f100a20dc87787bd04a2195c17082e72a360cdc45280510f59081e00d846d209e125c69d8087246a541c2e693cf15ba176c29f8f78840b07ec7af8c0f1ef907eea908f6b0062104c7bd946f2ada3df41e8824b1a7234d4a1886b710da21cc85693d711761bdc15f86532b0a573c41b41f394e2130a0f8cc671efd064615f828f17f1061635a847907a6057e32982bf220646920a5c2ef05e21e9a0a4c70f069a0c420a0cf8b1f022bf47bc41278a8e4522090c70b22f9046e17f9634822f006c07c80410506065c69081fd295e05040a49293061a04a2087c11b0006045a086d381297d042ea57949103f9041e1b08f2c81a72d5469740cf803609ec14080288187006c8d0967d06d1027e2089038811f107c9044081966a40a200dc01b019d008631086a48037006c01080d2808f11c49e3937307f9009e01894f2804322e400d8021148e006c1ab89488043006c0238a2b00421c8c08380270c7a14644c489370c5e28d439388d911b6229c3d98625147a16f404081270562255c2808103040e1edc50f40818036262451a86ed1396093c2ea40278e46009c023c0210a2a144c083402181021b6c010402780360d6a010c0210036011c1ad40218036008445c8a1306ae0e8c04088e70726089c01340478042020404f88b90036268a013c9eb12ad0086104801b8eba006c01085b90792006c01080810956041c01386fd1696145402384af05b618d4338899f03e6262c3c68976804f006c04080210956041c28a8047095e117422a831d064a0c9cb14835f27560b6c31a861d0ce21a9416791848043006c22a90ba8037008404780270036030c023401b8036432c04040258b563dea00dc0250036009c0478343008d009601086390036009c04780470792267200dc027011e0084227801b01620094286875d0cda0884023402580420204013808f004a15ac10e810d0c7217ea012c02502160204070802708b6023c22a858f1c8a009c22d808f08aa163c1ec8fe303fe043a012c10b004e116c04784550b1e020406b80e1089e006c05881ff0042102c33682b3004a04342b5814b02420f640878fa282973804abb843e82430f64a808ea3021f41542d480468217009c22d808f08aa163c04080d701c2113c00d80b10042102c085866d056604342b58e3d1d5654047d5410d810208743a080468217009c22d808f08aa163c1ec80210102038406b840b1fde15ac0df8ead1fba36b46d88e3f08fa32bc01887c70f921f3c909884b0f7a21643a5828f05160f9c1f4966d2795030e3a0863913390096040845b004a55740cd81970e7e08740af833c804f009c010851d0186144c28f808f0102006c012804702164cac0958229213a07c2085c047004e008428e80c304b2023c040845d08aa0c8418f834b164e18bc336862500ba43e425640c38296023c0238021010208a428e802708b6115428385bb0b32085c593843d0c7a030a013c0210a3e023c040845b003611540128027045204342898507025e16ec2cc8081037a07b407440278df2009c087873f1286042c4a3411183563b2a087c0270e7e1be409089bf06ee273a013c02100360094013851f0252144c087811102b305e4683410f804a006c094894b128624740bc810f1a0d009e0c286f9011e008420580270036057c0238159164e043428f8513065e18f4317811104ce0cac336805d1dce37c4a808e5e830b011c04782f502be1be45938021089e006c058926b0cda1b143128a6082bf1c6c37e91408297113c00d80b08243042c4a183731379042e1be83711289023e3ae802101021174227810b0c56023c31b863d0c7e19dc0af8121030a147c0a541858e3a011c39c91410dd2117422a838d0692061418f833506a61dd49d583cf0d52161c4d485b524d606440fd86330e52236c3d986b9141e24cc4e3888512cd07ee4a989550f3e251a0c8d1af0d0e2c3a0c2c2b308ba11541528d6d16a1057e010810b0c7a117422786370cee0204047839102430c7419382b30549042e010810b087a0e440bc871d0e720e341d380db07ba0f6c3839075010232a4090828f0ba625d44b980a106ee129a085c02108b6115408585230a1e) (ReplayFast.packedGroup 6 0x3b4c0d9838789ae156a1c0c4772a2a21b4435881310964074ab781b901f20af446f8b79001206fcae182aa8527006c23692af0cb20e042068f6f0b3a1af4a378f5d1ede14c415e88f104821f1c414880510260aac1ae83831da206cc149963c870700e40dc80f902ea53b4a5792888703006c23692af08ee5254ab5849c86f723c49c0951486ef051c73d8e791cfe1034a8a886d10962b2472981b9253a39dc01b83e706d3133c19bc1750efd07c60a3849901d2497c12d833706823df40f8835b90da21ac409901d2a750d0610f840d1ee6439480e886b18ce3dd210fd56d11e240744359431043e127a19bd56d028e39ec7418e79081a2bf4436884b1592394c0dc929d093639da12dc147093203a41a0833724be051c7bd84c31d0211ac043825b2252488476c425b9a9e096a1abd0e110d50d4e2388aaf11e10d0e3a985a9298250aa19bc14706863dec2618e81057a23c4b01833686870d040a3834306a3051c73d84c303560af41b09165107652647bf4343893203a41a1834991e21f1c40982bd098651bc17696bd252e3d72176c8f1203a21ac1e984710a6e1f1c41b86550cae1f2442c884b10260af402d840d068e50649e5942f0d721c5cb588241006e0aac3d483e705da03c4819434783a223921a1ce79081a130c0d586bd087a0d0c1a2c6b91d090d0e60280a116e50d062618147093203a41a08343028e3dec118846b098614dc7c78e8121ca0b143e387cd10521fa487796ef05c610d48fa84cf2442158476c837523a90d0e0a3833e8683130c0a3849901d2497c19f41e18ca60afca6585370022078219fd56d067e3df47b582cb0ca60f44b2f433f83560d8413b8e83067b0af447883378f8e1fa4409941d0637003415542b1a4224782136d0e527022bf20a3c26d06360ac40a39059066e0bac169433986c209048d94337828e0ac48f881bd028e11ac910831b81360ac40a3826d0636384c00d846b192247c40cf8045010e413c95785450a8e38442f083f107e60cbe205832b899e3c9218dc09b0562051c13691f1033e125c26183610de620eca4c8e16861f006cb4696c68563026c06a8e130036026c136814701aa3834238846b209e14bc32c804508d617a435e957107e21d142058b00828f09b4158830f0932051c18d82eb80364994236904f032650da0a3c26d05620c3c24c82eb0932021c0a3846d063701747b8414780364f5424b933b007249948d496d3286e0ad40de86590d7a50548da82a325ca17240a342b180360c3c1368497013612647068e0b00ba10342368659209e14bc35e957120be382401b846d052a130c53882b11bc90c3e136809b09320354705805d013603547068e0b081a0c3c18cc01b0cb211b49578e112a2a21b44258ac91bca06e494e8e09006e0f9c1f484cf0b9a1af48b7877f2de20c561a79072861f026c06a8e0d1c161034187946f1c110c463a4836e861f006c06a84c315da379402081ab08da413c01b86bd061e02841888e112a2a3c9443682db099e1fa417d941d01d604c2188c01b0d7a130c1b08aeb06de385c35c8b60861f14bc32c957123fd0bbe298859d0abd0b4eaa082b484db0bbc169826d2a820c36906905885df0b4c04d8e151c261adc82f8e090482095c70b42db86c20904436886b100a20f48b2954904a109b6169956d013609b47068f7d1ef63dac82f83d11ebe57e429b8531098635ec7bc426d89320b6c13682eba0be54e47b8426d80c200e4136840b081a02547b98f5d050a301a136c26d0ca60f4c35b94312b0e21b44099351219e14dc7b18d7b098509b603080391f1e09b47b9846d286e067c21e95cb01263b6c0a782ff24950b6e70a8e131c16417c57e95b91c110b4e06a82d30136384a169c09b01aa3854706956d08da0b4c70490cf0f5e21cc57e8e0b008a17a46e083f085a70f4c35b80d51922021c32982d31c16493c93b840b2b0e50c4708886d092a4d442978d7885a7194c1e9840d15fa21b49a8884b0a6e4fec56484c31c2244546f242b183665b6214ac1ab0de6212444383e90527157c140c5cd04f71d34b7842778ca614dc1b087f111b909b67b3905f1f1d099e017805507a621ac0a5886b04ce215438b954284d700bc436886b10de212c3de83e907ce01fc126838684cf00bc02a847108220f4c436886b10de407442a87bd20524d24aa193d900fe09cc1cc813f05221f4441c87f3116a18142e0883727f614dc0ea426387464eaa12cd2e50cdd07ee159945c828342b4ad293d6813705040fd809b04b200bc2388411010e027c14787bd294621bc118849d1a9e167412dd69b1f1109660fd8141013654847b242338d623c62116c8550f7a110204dc22d04660edc33f805508e21044a51809b191e0a4c436886b10de212c42a87bd27b201f409d8f7120de42b2116c22d046700c47b8422d845a08c635b8f8e845b1044238809b10d621549ec805510de1ef403e813b10da212ca518293191e3dc485693d729fa13443ef88ab17762324b6684ec84430a2c5a04141a4b605040fd8221005e092c238841100ea027c14787bb0f721ef4a51884b10aa21bc35c954327b212742fe84e7045a17341f48f74845b1af432c846d0ce63dd42cd867f07d20f9c26792ef1d0a1af432c849720621aa43ac82c906ce53742934221a8de3d74018821d0d723da20a0d25b03f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc3de886d102609ba1dbc87321de20347ce426f813e433c71740138136004c1db843d0d7a196433f840d010e11b41ee803707c650042d593db10da21ac414884b203a21541f483e70b9a133cb78826f0e9a10fc1a283151cba06c4a4e443f8362157c29785370682124ca4e8e6e87cb1f1c46f43e3892e50540a143dda7b621aca00843d0d7a1964206808707ba00041f18cfb02863954b40928509263b921f1d3db10d62154206847100020fec2738875100221b442588290b56500421e86bd00ea19640ba83bb0362522c109813907c60f9426784d50a521c9496883c9185d0f8e2e683e32cae5bc21eed3db10da212c41e9401087a1af432c867f081a0fa41f385cd0582133cb7883dd19f6050c72a43dd8e9a573418a8e6707b30eec4114143807203540a143b78026026c1db83d9006e1af423686590cfe1034a0085ab27b621b4437882910961ef41f483e7207617341608dcd2de20e443a6852f22350f66a008de702bb00c40ae43b7881a026c24c83b70002000c01880370b564f6c023886d10ea17f43f48801291606fc1ec927b1ba653d46fc43d9892e40c4a0e90f129da37e21dbc09b0d7a11b432c867f081a0edc2d593db10da21bc414884b0f7a0fa41f3903b0b9a0b0426796f10e9a0c540d8855f0a5e14dc1c88dce862b1dfc18a916e876f1af423686590cfe10342d593db10da20a442583e907ce173416096f10e9a05746e981b1072214bc2af415d881a4f6c436884b07ce0fa437b886f0f7a21ac42a83cf076d004e04d815d002600dc01a85ab087a10341ee8cfb1dd209b41ec8e5487bb57349ed886b203a21cc877880d11e23a421ebc53726a1004e0ae809b07ae4f6c4368813081a212c1f483e7219e16aca00840d0026345c160843d07b239821edc74d2939004e26781750efe11b426893db10ea200443990ef10da0b04ae685cd105216ac23883d31ce6004c0d8853726de1ac4aac855e85834f6c4358855203a1034137c05b2d02432481493cb058250ba009c013107a16ac23883d319d639cc0d883bb2916516c8c3936f038a0704146826f287220e42df43d9810e126406a959915710f5e206847107a650042d593db10da212c1f483e7099e135426883d727b621ac436940108e2021c136843d07a60f6472a8cf919ea33eca3287fd092a544477243d982ea1dfcae68ccb199e399c3fe936e87af20a46b98d771dd205d43bf8f31036214dc9b78d630abd0576238809b02ba00c401b8e230d6e2bf413dc87321de1d420aec40d01364f6c436886b10de212c42a87bd07d20f9c2e684d502ba0f641eb86b1099e4f6c43a880110da20a42d5847107a61adca9a81b10776084c0a7877f1c0a14dc9b7855f0c9a09ea1ecc3cf0d6e388a1e7c40d00aa550c03f82710d6e40120aec09b079e0f5c9ed8875100221cc877886d1026500486785ab197e32ec0d883bb28b6461ca458213051a0a1cb8781390fbe05721ebc09b27b64b6443743cf881a4f6c436884b07ce134426a84cf07d221d4400886b0b56500423883d3076e388c6498c970ffa4dbc6f38df90efe06c41e3c3bb29850ede206884b07ce134426a83e908e20f4c02a94a3191e0a2c10b8717028214c40a587fd106d0e9e0a7877e872b069c261401b80364f421c9c01b26b50e4600d904e871b006cb57437780364aba1a9c01b21e50d4600d93ce8693006c96e411f8036047a1a2c01b20810d0600d8460823b006c08e4029803600a219fc43324ed0c66030947c85db5234b1b429380b6082210fc6b7276107c615e818c81370a4c0f8821f20b20b4c04d429385da087e1a9809b043e0c641498350863307c482f8f5f04823df435b82571efd087e18c809b043e0a4c1a443198682087a176d25f0135087e10f809b24be0dda10fc1471d02087c0a38e7b1cf2103404d81f10d7a10f41a28aba843f051c0f8821f1d024f740dc833f0985026e0a3809b1ba238341768e13008a11ac1c88e1511e2407443585e9249a0e32176cdd11c26382c20683911c2a0c6417684c2872309b470590e5203a21aca18840b201617a4709426d88ee09b21c6cc91010e5454b4d8e108637168c8979109094106361b0853b03a24a543e387e910260c6c0c641cf8ca60b1416587af20a6204c3e68835103a22dc92c9045252a14f417194230d22073ca5983bd11d10e062068d6e86d300cc3d443539ef60edc1a983768583058416090891189096e26b83d11052212c41b856123ba19349ac421faada39ec7418e791ca61adc20687b083e3096c0a3849901d207c410f836908d60ddc7bd84352a8244948fa85cd099e0e34695436986ee3dec01c808706a61ac47b88d4f081a0e045648ed9037203e41b48005006e3d941508163072254547c4843d02ea150c69094088723016c436886b1026407480f4381881a3c64b688f8886d32b241f383691db10d4e1a9840d1ee1087e10f8f7b06ee55041c0438d900a02147b292211db206ccb64438191e21f1c4098f8f219e3d921bbc1471d01087e7bd81471d023dc4206821e83e3096c0a3849901d207c492f8293803611b4957814706ee11dc1498f6b1ef214c42ce8381081651bc1c882bd11be0e343e343919ebe00dc0268007071e3b4c0d984d705fe156c9768118871f00e40dc80f902ea232c944438d9ebe09047bc85311052204c155835d0706) (ReplayFast.packedGroup 6 0x1d446f944fda53a067c22484f18c9a59bc40c43cf88e20f4c1e7936f0d6e38121e7c47107a64dbc3a88e04842f4f1c43787bd10d62154436884b081a00c410b946907d213541e744ab895623c210bc031042e528a274c3bb0cf11366877918689a716940c444b983ee2e92258c74d104512b692f8e9c887f4474893933b264910d6190801a8583032c8d54255a4b6395a106c2552a35050e2d785a51ffd000e001814284030d2c185414d89f205320e4c03901aa0184893911d056e06fc1708827041905fe0bf91b48287072404d814304020b0421a843e89570af4b8d87c6886b11c421a91f5099e12ac0d8911e8957021c21a846b224a12ac8fa84cf1b4212b401981af0b9a16ac47887c70f9a20a42ad84492b1112b623584ad24423c2c688969a895b3c440dc96da895716ac8fa84cf095a368423884ab223e06bcb3c8eca895b352c983917489573d6469684a5ad363d4a160c2010286026c0e4808705810e164368875105202144008563021e0dfc10942c1886a47d4267846b1ae211c46d08fb724423b9c0d7911f2d363eca100c1430136080421f86b91fae36842068385006e4f6c43682c126c5117602d85ab1faa1034a0096ab2d0253d478881bf1ff64e547ac443f88e2525452d420180b616ac7cd840d28025aacb4094f5037e11720a1c1c9010e12940a1809b0b5610fc0438201094f1ae475d443f886a47d4235912500720354030914d0126188421f4201886a47d4267846b224a17342d5847114b60804436887519ca20a40428805100245d4738968d2916046c0df93931cbd050e2358e8f1ae210d489291f50286080435b8fb6894b072424c826f0136021c25584a50d72129c74d8d892b91129e24c805d1d75129604d84ab010e10f42538e9b092e1292253c47114b621d4400887321de21b441485ab00ea0f4c24c840d00ba0e1401b94012aaa337c6718e5f099e13440ba877f1ce2069429b936f0abe16fc3f284a68957126422086b70932110423895b914b5129ea2d952f2bb61152252c0391d363624a3344419d720fde02e8fd484df3a3c02e8f9a823700cc08d420180720354030914d01261884318850515a62aec1fb8ac68393026c220826f039238b424c80b3039703a4a9f41c980b61044905937d27065a0443781bf0f7a4aa422e920b10d6407481488552a8609cc38b841108e24f6443787bd10da20a49be81c90396016cb4085ab07a600bca0892ab02960a4410092ca88bb3b9c79793951f650c3e7798f3b272a3f3a137c09b088209bc7168e211bba026c2d58087061e392cadc8d5e861f01142358cb9092e117420591f507e2133c187933f2d36380c6f8904d1c8911762d58471093a21b441492cd1be206bc65c84312d3647d49718e44869303e4690834884df09bc22e4461a67e3c4222ed20b00aa104443787bd25523e6c9668ee6823706b408d445b8926505c8824455877632ca220c4410135113e32b88368883103423885ab28024f6c436886b1096407442a8441089e016cb4094f5219240a4a5d93cb285e06fc0e582730e2e11546f38e1f272a37e222ac3d300625a5ca34814b02c34b0c0b0444f893201747474441a7b621ac42a901d10da212c24c805d081a11c41e98385006e173c1f3844100b65a0481494bb279650bc0a588c10e2e09cc81988810a6a22c441b86510c0911061378ddc8103053c04043e3a8d20fa404f92ef0f71005e00b9366870b10349ed80371b3d0e0ea3c8e68845b16ac23883d328024f6c6f98d151a2621b4435886f109608b48234081899e1dfa009c1b10bb1000e0098003010109569bb943c8007026c12a808724be10f435e865907c6000c2d58471077606c41c1805b15c20e1424c8fd3079216eca2543858b5611b41bb8385233e59941c6c6b91ded0e0e0d883bb0d7a1102143c1b12bea5272001c087087a1af432c83e3007211b492f8175050e0eec0d8844f00060e141a281b901f20e0cb7e9289022e0c7c22b838c870b1af41e483851e7d113e0d8808724be10f435e865907c60eec220ce9f07920e1635c8b6e8007016c2d58471233e4b246a581c301d6003400187c70f9620a4402836322ea083c26782dd21c50a1e2d58e8703622b847cc83771e4e467c35c8f9e84ab16ac92d846d0d7a11c4220826f089e37a40d782551baa016c5708e2b06ee59946fd4255a4b609bc64c8c9d0b5611b423883d3072214bc120845505fe0eec01981af10da21d44148805107a20dc400855b0abe095412883852916084c26985bf051a0a1c3f0444f8b56496c24c83bb089e375493d97051bf5113e92d85ab089e115652d86b91c61113e92d846d072214bc0d8886d1052157c3a98e30888316ac23884991c32104402a920b10da21ac43788750fd2407442a87bd1002550c95485fd1dbe06c4a4581bf08823a1c93d90611e4d110632c84970d521a9487882b729da3c9c2e29164887f145c2828ac4878f14dc9b791750abe194437a84bf09b109be9059377013d0206009826f013602042388a5b0b56497c6af83b78d723f62040c86d10d621d440085ab203a204c21e925f076e0f1c867808087bb0bfc3a9838a878f00e423680d500c250dc049819f078d0ede21e925f07a6021c6b08f9d1b423a1cacc92f11f3102060408e9c84df004c04d925b0b5609bc9058d5f1c5d09be92d809b076e)) (q (ReplayFast.packedGroup 6 0x5bc10e83f500061454a3786bd0a46149c70c88f1057a09043e3901d102621ac155951506c238ac9c58dfa8a4f5254a8a942b0b52149ca808f988a4f196424992851f3e1ee404f4523a59e145628a816e8a334b347164515a59a12fa27ed5011f3512fe478901d065721aca4b942a82df0fd4001816f081a10441958c030ace38b2195d2cd02b905be10e867f07ea000c0dd849902de0cac9ee805d097d0cae0b7821d07ea000c06b84fd278e16a475d8de102e201040dd90e728de035c195946f0a2740ec74944fd87ea000c06b816f043a19fc0dd804110da1fa442584bf28de1af4873817109fa374c01b83e7099e1dfc09595831b9d13f6436884b28d22ac4267969e897f3774253814082df05e410e83f5000606ec0208471097e125c0eb80d71806159c99e91a91e7641940518d891c5a490c29b845302de06fc0f18fcf0b3a5454435885510ce550c2bc85fd2a1d12fe23884bf259a127c278c6b91d3d12fe10e886f0f7a4b346ea8e9b013e51bc743445d9bba027c747445582721d6a11ac16d203a2154942934920524f2c9cf81bf056e17f400e806300ca08d43578c4502510ff6228844d0ee207942cc43cfa51e0a8caba4139892604e21dbc541068108761fa800309320f3c10e8d3119a6038423684411faa103405982d1057a29e210ec3cf043a0edc72543cf87ea000c96683fd19a605b4070846d08aa102c206955701320f3c74d445587ea000c1fe8cd3259a115407082d1057e29e222ac46d03ae11521fed2cd043a12641db8e2d00ba09b46ee43cf850a3afa10ec21d08220fd400192cd079e0ff40eb80d708aa419213bc1ab04ed115624c805d0d6e3cec87685372d4d0ff61fa800303fe0fde20886b7286221ac437901d0f7a439404f821b1d350f3e10e92cd1faa050435c9000876f01041fa80030376159c236929d043a4cfc1db8293079e3862149c293093637521e7c26d1ba50ede1e98e2f1bbe388c12088f1081a00dc02d81710f8e1f243d5884b01d6477a10ed25b00820fd400181bb21ce4f7494e856703fe05c41db84110d6e08740c88e8706b650c210ec0310656027c10e43b787ea000c0b880410376439c9ee929d0ace0c3c0a086b90656027c7dd432b882211c43dd87b90f7a212c42a886f28d24f649e384cf09ce166cb52430f80aa3e7474e92a3013d05060188c8f29460a3c0a041c9892a4aca0aec40d0822375200bc6b7076d000e001801702b9058e43a880110e643bc24b81c8802f548404d801702c61034a37847111e240744358a5b045b1ae47eb416388e20586a4a9378827315043308340802f54840b0809b010e19fc125946f1d3608b46ee82a127b621d4400886b10aa21b441494011cbe10346728ce319be16ac23883d3036245141dd81bf0426053c09c843d28fa005c026806300ca011c1fd81631ce24dbc29b9175038e17042af874f2065058e0dc94ed02c62d9c1ce8332845b4f6c43787bd10d62154436884b081a015401894692a860fa403f84d5196d0586a908160842f46a4b2041618136125c043849928de01740b08d892b89058624c805d1c5a0154905886f0f7a5a0c779841108e221ac42a83fd07f621d4400886d1b06361c2d583d303620eeca458213037e053c0b08f3b061e0cac3bf4161907a20a49b79175038e208c2e08657097e1bd4990415d82ba000ca90809b02c2085c1168da11d35085e22e8eb882c3010c04d8499056605842f582a1052e09941238619042e0f1e2d586b7071b09ec6af422da5be4f6a10bc2b30bd6006494e85ab08e20f4c10b8e9d166a40a43e3901d09e221ac79e93790372102c6cc8646842f4a742d5847107a650049ed886d10d613c480e88f1038339840dc8e7282c303a482f415d80060584a90809b02ba085c24c815d03820174ae38e2c838316ac82f929d0bd6070406a940127b621b4439886b105243bc27e83cf03725b346f7421781361264905886b042e0f4c02e92f11f9d085e20884710136482c02a886f0f7a5a0c43688290b56092c1e982b3253a17ac0cf84f1042e52743a6945d10321ac43269586842f085c79c81b91de1057624c815d07ee16ac23883d320be4a742f581c101aa50049ed8df310da06e42788e0482bb12640ae83f6828300c42088471294609c40a0415d80aa482c43787bd2d06092c2f5822d02ba3bd2116d20b10da16ac125847107a64a7427881b902ba3cf20b0c16100050716329936e82c308b404d85ab02c2125404d9521010e07046c495c51c590706238905f01aa38bc35b827b0941058623883d30136104402a816108da11ac24e8d831b0e3f54436886b10de1adc41488550f7a323c9ec96830bfe3bcc88a8f3b034a0f1a0b0d52100aa10442b2847101360e346c18d871faa4de435b886d10d621bc43a8c8f105221543de88010c024f64b418ef3222a5bbc79d914508aa45d40e081c502c10e3602a8411092a11c41e982b30bd6144c35886770c9a4de4436886f26de1ef4b41851507260e3228ac6b71e79144e2f580550822125423883d3094621b4439886f21de1ef4b4184f10a260e4c3a88ef48a271d4479e44f190524a740cf936f0a6e13c2116c499045a1436236805c845b026c2d584992a7212542b2824b01364f1c4368873105243bc10b805d05664a742f5819f09fa0f3c1c9850d0d621adc116450da802) (q (ReplayFast.packedGroup 6 0x5b449eb81d9048508f65768537047a3732112c1a701da09041b087ab0fd64562032c22500ca01d41ef8499061e2b2442987c30246017479794131ce10c3e03a83df008e048c765406588e20f4c0328ac909ae03b49038849246e406cb4e406583fe011c24c830f00ba397c7738237068e019482a430f80ea0f7c09141d98d6221246e781d91e32381211ec3431be90896112947104790b6ea0f8250847b126402e804704790896023847105b60c3c11280e1067a394473380351592214440582ff04824bdc9a0433d808e0cf45768e5e867b2bb423692a101c205ec2da80471caa0d8424d8e61087a04e41b68aa0861f0bc4187826d008e11c419e8ecb1eb20a2c01a84d71e321ac49eb433d808e11b4950819f264e0cae76084ab08920d0c767430f87be048c70142f186c20cf216dc04705b60bc472e8aed1cdd0bc602382f11ca24ffca8a42f1808e0bc42ce95151ade21b472f882908da4a840cf94f71cc50bc66e6859d07010b6e023837b05b64c9c76442db86f6011c16d80e1007205e40238aed1a1a0d8415e843d15422a141d2816685b737bcabb838085172b2476542219592378a0a8c0311e3e23c4a3483e90f92407437b87bd10b221ac1109410827b1ae4727412387ea000c023847107a608740eb813d0246054432986b728620644436936f1e4d05460eb80d702a20a2c7ce8f270b8a125c0d586f3107652647cf428b805a090404f828f0f762014af541519dbe3bd4761809f092e1bcc3dc412383ae37a470c8dfb036600cc17f8537024657e471741239c32075c6fd8c9f01ae4cf4835836105b62a5452b9515093a048ca9b8e2b0b364e6209ec3f5000607fc023823d046e0fd40018047006201540eb80d708da050435c813d1dd62b2426b884910a621343e1886f285201fca8a815105160bc442a95430bfa11c49ec81410d6205e41e98659092e0e4499e9415206214bc83587431066195430288b3110613b425e86cb01de176c5a0923705522a9a09ec03100aa11c41e9903b051e09043dd87b90f7a1ea4825884b10aa052c43785cf28d24f649e395150e3204f42a5963320650bc65768f30847b075c23883d305e2126c11e42f19bce2bb46fc423d81ae075c0bc846d006e090411e8ac909ae2124427884d27ae414443786b12a2a090c9c48015009a02ac3d3819f01da381416ec46d0cb2125c1c894150a5e04e429f85db24825bc2121caed1c0108f66f98de3092e06ac3798361107652646fa421d83fe11c410e823d044a08dc0a086b90a261eec4258ac91cc508f66ea8e571d0e00cc14784f1294508de01886b729460a3c10d42259b9a374c01984d727ae1ae46f0421d88da07fc10e8225159a08d62389495093e1ac4293830e844b016c1e98de91c3200cc47884ab04821f1c80e86530f5221ac71780ed2a2a37ec1bb8e2a843b0f4c0b78031043a439432987c727f6089482a421d86b24f1c2d495011dd63c7c564416f91e205bc3e3925d1bcd05be120803700b60f4c47884ab0f8e1f2480e86550cae212c3d4885910d62b241f382f1285e5454645965482c701949e3413b892e1bca07dd473033e058a032c0311e3e0f8a031d2a32075011e23883f5000603ec6988cd302da0384236804708161034aab913501323a6c0268285057a08b4807404787ea000c07d8cd308da114c22680e11a6205e410e81bb0082011c6c48063079e3a6a031c2350655011e1fa800301f6334c2368453089a03840b68179043a06ec0208471093201740b78ce502763acc083849d10d6215402386b1273e0074026806300ca04ac1fd84cf09ce1b341fe91c31d1d041e67281790b3608f411b83a1020d011e24c805d19ca05e4023413b99a611b424c805d19ca114c22680e102da34c403a81790082040c238859d2a2a21ac42a934105d210f402382a10c76013452786b104de2af41fd813b0fea1b32023c0e105d210f40268167008e17f420b416f82da05e411a886b28324f1c358859b282a108c11e83a3020f10f40b340fb843a19fc1fa8003037607fc0b7805b020e145407d9065089a114c121835928324f1c358859b08464a143dc8849285251a40a784cf047a04b41a590a0848706ec9ee8242820f1034208851908221034205816f043a1264236946f254a41dc47882bd04821f1c80e881310d60aac1b08dfb06ee38ac08386b92909041e92d8e3081f705bc0bc821d07ea000c0dd80410a2a03ec236865928de1af408388f3109221ac9e395150b3616a416e938b092604e422d83410846381c1b7853f0b161dc40d58361057a05c42ed8239168a435c890836685bb016c1e98e1f11e205c401b82410f8e0f9c88087a8820f0fd4001821d0d7a51bc32c867f03fe0d642919419278e54540188f1f28d20fa426785510aa6173497796f10f7220ec18a941120760b7408383888a4700c410e86bd0cb211b402d83f5000606ec24981391e324a14a3483e90f72133c2e694292de2053c184d08f025903ee28a816f043a0fd400180fb0487525412140fb8cfe07fc1ac93c72a2a16a47fe81ff0cfe0d649e385a90b365064358803100b605e40dd80411e32116ca3483e9099e173497787b928524d14a08814f01f60a14184903b1f710c2609685df24da0c2437380a502710d66018886d10d6099c425901d10aa086ca3483e920524f2c26a83588a2b) (ReplayFast.packedGroup 6 0x7762078aec83270eec8b44101892e01849ea911d007251cc1648193037a445c0ee85c90052132c0804195803a0652135c031269e0fa200dc01b0cdd033e067861884cf136c1f7423d8b3a574a10ec65d076d086e29a844e830f03bc1ea415182a23b020b7c1872691057607681a7023105068f386a8827f4fecaa8402b8d7200aa091c1bf23d9041e2c8852b0e5a20b204fd22d0d9101968e083e6808f44ec3e6400387ea000c04f954707ea000c083809f008e0194208840d02ba0a2c7164065808e07fc083809f049601940eb81b7253a3a6c6ee84a70435011e083809f008e11c40918411081a37a4716929d036e09cc6fd4123813e01940db929d03fe041c02381230306016c10f813f097d048e7798df104da0502083c09f2232102c083409f87ea027c001812302de09ac206840b04ce011c10e823d07a600cc01c90b705d239a40268bee84d705bc09183f5013e000c2068411008e38b40ae846d01ae075c6fd8de91c320f4c13b81611c5d099ea388e86847b03840eb81b71d0e4d040d982ff291a295210ed4711cad05be09183f5013e000c0b7840d008e08748e4826704d603849a08285047a410c478426b88da4a840cf91c91e4e171429b9159203223c2133cedf1d8623c4119c2bd04820d84b5f421d81c23e6c77980a326820bfca46822d153105be20684111c5a11b42088047081a37a470c81b3082202cc206829311e204ec71787c71bf60ddc4148e2b29ee38c20b1c5310b3a5304a424123813e102c1fa80030246038482c935f2015048e04f840b20160fd400184110246058c06b935f20b1058e2f48ddc8247027c205900b07ea000c2068411008e02cc11981230bd20bc40768e02824706dc9af8596820f548404fc163013e019402383f50006075c0db8123007247240708e9b1cbe2b24426886f02f6041c9e3412380ca0fd400181d702c6027c02381231d3611749888e5e82c7027c1fa800300ca354c0eb816324b637720b1c065013e0fd4001816303ae496c017828f094e528a0b1c1d724b63a3a04fc3f5013e000a0a8cee91dce0ddc772413f95922124b68813e813f05440b7816303fe01940c1925b00b6087c7db809f04ce1ee4a8a813fa03a215409f416382de05440ff80b3008e08741fb8fb71e22058c7ea421d8166019402391c9043905460a8816f24b611c4a4a849f0d724d4c7dc415182de19fc0a8414182823c7c35c830e82a301d4023826b055213f4059815102c7016c1e9816284d701d4091416f80ca06dc0b7859724b60ad20b7c065036e09ac236804702de00e407082b501510c3e5648f1282df05bc716426b80ca43d4023816f024638b20b1c26b02c50bc61e98e211bba00cc12088f100b611120a8c1511d1d0aa66f895011dcd0a2e06b905e82c30bfc019836107224cf4297906b044a2a54026831327121b543688548827700cc1e9805b09561124112406582c204ec03283f500060a2c15495211e750aa682f80e101ae54846fd8e6928de015410f8f3c85170a2ca9081a929c10a2e82f80d724b611c4139827728de3a72139c0ed00b6237c6ba87c684ab16ac04d423d806657b20b0c3f50006019411e825504e63cec235804502c239c2139c255047a0fd4001806504e6497ca388e6884ab08f41fa80030276019414582a904aa08d4747425588e20952154c2a928e23a6a154c0ed1c5a3e6c0168316851704ec11e806524b603b41fa800308e2048c12a8e87283a445c3f68f231f3109560768d7510da127c120803301da0d84a0e82ff0fde202c3d7825105b20aaa11ec3f5000607fc032823d04aa0a2c070953f1e750a2e79d8e031e5e016c10f826702f234b47ac95150949095611e83f50006019423682732542067c92f8f27095611241a18f3e847b0fd4001813b047a0954070830c84ab44a4076805b043e11c41e9925b11e21f1c3e487e926de1ef48ea82a904aa1ea40168e4a84ab05e412a94131f6635c4b4d425599725a6c722423d8276019411e424380664c8a11ec0ed00b611c41e988f10f8e1fa49b791d505520da42e2413b82760194023823d2a423b0a11ec065047a011c1fa8003048654840238ef28487417c06b946f04ee398211ec04700ca016c10f95211dea51bc779413b87ea04ec001416181ae568a09dc16100ca0a2c11e80470276497c761423d808e090a09dc53701c2011c11e886d10d64d4409d423daa2a08f488b82548277497c77a813b1cad0a2e0b08065008e090c139d25b0245090e7798e5f046b035ca9f416188e20fd411a8161013508de1ab9514846b019411a805b043e05e402388f1203a21aca8a82371de63444788969b1e1508de023846d2542067c178832a846b01940238237046a3bcc9a98ee6846b11c411a86b724ce127a11ed25b1de108d6059925b046908de02382339bd2496c6f8406587ea019400142218072035423681bd015504fe9a49029279650bc1cc8273027e075443f87f283b3038482f406580ca092c023849903b2088402e823315923c7c5768e708467126402e81511cbd08860ff905f01ae08845648aed1e3e08dca378e728443092c0a88047046e51bc73041d980ca011c238849903b201741108ecb051639c401a84d704da5b449eb8f5904663d4a110caed008e551c6f841d9808e11c494e905f033e035c070823d1bc608846e7803509ae)))) (q (q (ReplayFast.packedGroup 6 0xc9c654861f054a0a3c5e1426b86c21964236834502720dbc24986bd282a06d41e495d704b3028454f42498f761d4c2d6913081eb000c1e98e0f098603d481d8361088632543dd423388da196424983410d7a505409c92710082159c0b881bb098a176cb78921d0611018e02392cf008211b40ee86bd0cb2018c12481b914e249ec05e8497072250542a38545046509260ee80030d7a0fd432c91af049238f47d58f811f8e0d547a58055051e40ec1dd826b0f76173441e84b12de10926001825904923db41368f3684b33cac1368f60849311e400180f504920a3c207903b26ba1eec2e6882907b65bc2124c26d1bfd03d601b800307a6383c6a08d3d01ea130a031d2cf000601041e983f50ace06ec12180631d5639b466b8cdb1d163a5c6ec8479035600dc07ad03b04820d8402a828f081e4d743dd87b922ca17442e788050f52086c15d82b904a203cc07886cf05fa20e2031c06301e9090e0b880f901de04a419183210e5e0d34039830f04924bec32140f580060fd47d58da71b563f1c1aa80f480c7018c0d5805b08fa0d620eec6bd008e19642368cd303ba0bac0dc837726ca5bf408b85470a8a505c119c5db2de208ae90e831482ff0d4c0bf41dd8006011c2368cd302ea57340ee927102720dbc08d8325064e5c4c693861f059a564469f411b8cb211b424983410d7a505409c843d0bb6046cb78857d08aa4874396852883bb011cae6800308da334c0ee8e6d1cfa09b475541dd808e11b466980032ac246bc23e805b03ba3d2c7c081c306c20ac20eec46d19a6056c9a487c70fd20cac87f84c280431af432c8341062e1cf43a180210ce506d609c85db2469046e35e86590272176c08d867280c7000c0318f3682cf00bc032406380b6000c6ff80631e55056e0e6822a82af11f41e088c2825f1734929410180d6005400e849724e21dc43b782590dce138c183812e81df03e40da928880cb0a3c46f92a302ae1f22023c065008e03bc080946f06f600cc02d847d00060f4c46f92a30f92496c714828f02af041403d4101a8de1af432c800302b604041b48dff0a6e055a0adc46d0cb2000c1bb810106d238f429881579a56135c414884b23ba1734b78874d03661582080c05b08fa000c70e840f1592418c42440efa8de000c7718ded01de4d4c77740ef881e540206dc40f05e1011e032800324be51bc0ab804701b63cdc09d8f9681b703bc02384d70072038400196eb08da51bc02d847d0d7a196406d956111be1f1c414884b0ac20a048ee40db80061af432c849302720bc4a0a836f0816036c09d840b092650540018d2702ce0af40bd93410b6a3d443b891ef082e18a454740db81b63cac0b382bd06c205ec2da91ef150103be00180472dd6497c02d847d01de3cdcb328f6c81df000c23e946f00b60d0c077813b098503be26b805b08fa000cb3281010b5a3d42023c46d24be000c8e483770366011c7b6832b1f8d011e001805b28de472423683770366135c0ad84d70366016c33f8003008e4c24080859f1f0d011e0d9805b08fa000c1e98da71b563e041dd88df0956195432b8101008e1f1c22485ad0d7620a412188bf0ac203bc3aa884482b73d849848faa82af51bc02d847d00063b8c0ab82331d8d055e23691c906ee3b540ad8f0282371d6c90e86d30d91040602d847d11be12ac3e384492ce50196001946f00ca040408d815706da11b400183d306f600cc92d8e291e6e0154076828f04861eec03d81551eda035c0b041578236000c0ab8e8b06d237620abc46d0006055c06b81dd06d2000c1e981611bfd077670e81dd1e55055e001836706d21af426b8ca91bfe383c0d480ed25e638f40ab82dc86cf000c7b093131c39046e35e86590006396c6f68ec7092e046c92d8eee8237000c771828f00aa103c81d826b0f761ee42e6883d2de21d3437983d901ae3b52080c06528de000c92f811b08da0d9c0808e9686cf11b426b803506ce4a840cf83811d1639b417f80ed02324a64a0e438188da0406080839086cf088473e8e6d01da3ac42d68aa502af221c80d941c8237196472d849708da04041a04065a8de000c08d836702ae075c7458dd90066496c74b84d7081e01920abc00302ae39f46ec931306db496c74b415788da0ddc35e865900060f4c24b8391282a14bc2a2854706da0dec92d8e291afa3f1c02a828f0bb65bc43a68f6d048200cc0d781550b4201ec3dd8829100a15740ab824286f7000c92d8f9686db000c1b68e0f06d23d821b6c003035e4c4c6548e1d1c7a176cac596f1111e1d34420959a86d3103c2c643678d7a19640018d091a0e396c7718ded092e11b40eb834106ee3b542a285471e06176cb78874d24b63bbc0d8903b111a527208dd46f0d7a1964001925f06ce47241758e8b1d2e39f423684d706ee3aac17f83bb2b160a1c447888b0e9a202c3eb96f10b9a046a1b3ce5b05d70354175434386863b8a1acc36103a20ac21abd29d19a2417a119c23311bd0d1e0e6948a86873d84b328f2a81eb00dc02d847d07a6237c15e84ab04821f1c3e486550cae1ea4409884b10b20aac1f38ac9285e0d8426a84d101e90cf61e085ad18a9011e02388de86571684570415b8b42056a18bc5490b92132c014430f81f200a2178d28527210aa6a1286a8840f0d44103875a8527038c97f4273a61a0d02136c5a10311) (q (ReplayFast.packedGroup 6 0x2cc2055c1af0575014e029846d0042011c13e8e1b01563a240998fa306ee3ca415e836103be3ea2099c04f08ee58e42ce9515286a102c9528f9481571af40bc846d0cb2125c1c8852f02660ddc0558f29062206ac1b0925b1f523e542d486b9082600c48b38294826711b41c8852f092e1af432c8fa30b3a04cc79484d324b6026c7ca80d7082600c414a41338b3a14bc6b2817903ae151c2a281470136176c7ca81b121d65bc4209803127be0e8c77041018e920daa055c46d0cb2124c1a0853f0d7a50540da408382aa013c8d6405380a609f401080470106375c055846d06ee37f40d584771c7600ac15e96468157011c01086591c6a1af40558e270bd24a9452c91db08161d3426781328157011c0108dd71c6a1af42ce8531057a06346fe81010b9a02ac6f5804124f6058e0dc824282030af40c68dfd0d7a11dc32c96f10e9a058c11e905110e204020b1c4cf09ae0c546f540ab83660aea041c179010611b432c8493068214fc09c802f00a609f402386bd282a176cb7884550e0e476c0b184770155058e74a8ea908260a3c2d4808d877a1ae4885408380a609f435e80470cb2020c2f492a514b2476c205874d099e0234099c2492a29020e35e8047056200bc32c80830157013c14796b8810700bc74a8ea308262b7414795150b9a21b443796f11052201442587bd0e9a2b24a34808304820bbc72c84cf029e04cc128408daa023a8a029c46d0722014c1bb8311008e09f4010808d1bfa0d840d586bd1c7616a41de86b9188230ec8528b60811b496c147804704fa05e4029802f08da0e4429f813906ee14bc24b86590d7a50542ed96f10e9a1154369808d0136035c2b39389002a013405582dd033e104c9d3951b0f761ef44148085100a21bc11996271e01023624b8659282a0a3c0bc81b1077616ac2af888f112243bc420880128b60b7c1c5948b04261ae415b82ff037e053c780808d26c1051e0bc846d03ae09cc0b1814680a7496c02941638362476c197900a82c3102c7924053808e09f4010816300a638d46fe81ab06c2018c71d4053808e09f40b1805308263efc79a81ab06c2018c7e240538cb2011c13e849708da0e440b186bd051e14bc029809b01ae159c10396f10b9a4e9c79a8eed00220582029c0531f7e134c79a40538b5606c41dd828f005e4e9c9ef85cd0ba2173c26896f10e9a157c447888b20a221043de887107160e24a8d94fb05fa01440298f431b2a0d920b1c04704fa05e42368391004219642a3854503ae051c0ca8e35194e06c435e85db2de21d3419c8162832b09f40eb814708da0e442a2854702f214bc24b86590d7a50541c085db246a5bc43a6828f0776125c0d885ab0abe223c44890ef10020b7c8a282b7037e034480680a103290e8e2678314874311b494d8399891e196435e860f281d0e0687894d706d50dee0d881b31bc90db60f287710b250da6020846d21ce3344056436780e20aa219ec80b0fae01da13ec6bd06d20cf4236929b091e19648e7860f06ce09f4154436988da4a6c19e806d06cf123c307903108121d0c2644359a0b2165c0db80e8867b1af419e4355808206e4873433d891e1964236929b0a86508202fc5ab00bd0ce635c8e3a85d7139c2ba42c983564382080c02b1c750236080900c807707442ce93848043011c046802108da0bac01c947301aa00ec4668fa080774f5415b9265037e067c06a8039119a0ce47a04021811a05e49ea82c90702035424b933b00720bac23680610cb21af4a0a91b500764d3401041f983f20332178d2f90135023697c808c82371fe43fb87e9203a5012046c2f1008e046c75080471b1e0234023925f1f7a3ddc7ed85a1039a06c4a4587f90fee20a44338f771fb60734240958b25c2160477c84cf09ce10f40ba9644865740740e684812285046e178811b02f2023208dc04702360bc435e809b1d520c862dd83c90d720cf208dc2f1013605e40238477011a046c7d181cd0b4a0c8480e886b09421ae47d4411b85e205e4195808d887a11b435e865909260d1409c9415068214fc2ed96f1023611540ba872d037a5674325808d286d0cae023925f05e2026c195847706aa0af418b8fe686ab026c0d885a5039a00dc23b91450ff21fdc1b18805203a21c45bc942d094250ac16c8009223e0f84129434381422c8a195c46d0cb20af41958fbf068a3f1479a83c10b5e523a195c1cd16f21f348778d511f890c8e80e8321857a2de218bcb1d00550c1e0d7911e85e3011c23691c919a60384b72925f05d24d040268285060e3a24a6c82f11f510c261de88c2860f0b741e883071e825a2c77c4307860e0c24b458e6a861311dc93786b92d163d22183ce591e020bc623b86b924dd0b7679a8a6b1dd90aee8ee9191070d0ae62ce853122c25212158c47308ee3a8a140c36103bd092643688290479077e0d59499298e20ea0a6c1df029905feb78874d050d00ee030803b02fd08ce26b82ff129e04620eec1b3077a1d4c89580f590860f72023d46f008d018ea7b88432931011e02392cf000611b40ee83f50cb2018c938834504660a0407a8f6d1e6e2d7412442818cb211b41a28d691e563d84124c3bb04d503d6001865908da018c1a2804707ea077411991af24e2124c1a0852f01ea0a046ff903b04923d42140c3bb0cb211b41a2813906de0d84135831d064a) (ReplayFast.packedGroup 6 0xf6e7fe8ff70836402c2f6846b23ea0a941f99679099e3e441ed8f1287e7106c88c82352bca3934a42886b203a3aec91e9000879b013c1478be8866b54148e3841d07ea01d41ef9301079a31ac20a885f11b60cd428d863527750f8e147945a87b706bc15c43d9a4121db48c743d582aa19e21dbc46b076d032e06586dc829322249704097a1ba052404b433598de19f439593b718da0cd483d8c34879f070ca9742a589b61e6c20d860f091e254430b871f0a061924152831d22925c441b243cd80ce13fc28b84070c423c821dfc0392d510ede89292172a090cf67cc84131c3d0c863af83cd0bf20fca0cacfa705fe3bfa069c02f01a503d6010805101ea06547f886b51f0209ac1244195832a0144190419581ea01440108f8b0d6601441358194867300c420990ac834f06941c392ed24c503d619c85a7034e014401085bb077e0cf407a83c903621d4ca7b8c5908da221c44890a9203621544008c5b1a1e1d9437e875b06a211bc1d78eaf09223f7c1db8e4101aa54e47d7913d03ba3d3c5388f06876f103c9ec85732b3d0ebe0e6959e867b0ce40d380510b7600842d38fcb0d6a0f043b283ae8673069c0288f6d07a200847c2853102bd09262dd80f4845f5b3c3b9874306810836439886b1176219c19c41a780a21ae42d181958b760f240ca40f587920eec62a4065892201b43b284730b4621ac106868d10ce0adc2fe918f0af61022028c06503ae014205ac35d279101460288065004202d47e38ff11e9655843a981ab01ae159c82f8f031f56135cb2696b50ac102d602880650042069c07a80d720be16a41de86b9057e0a04796849b221a3d0c05a8e0081eb0ef47aa80d70ace417c2d48753035614dc7868fb501ea157a0d3d4811fa216a479c87530a6e06ac2af9479110d01460d3805100ca09241e881d7045d09260d380510d6a11fc3b280650492515c0eb88ed28f23cda175c53107a2057a117d56102bf1ad423f815e845320a44774225ad9a221a106c49100da1acc2d1847f0eca21cc435868d1176219c2fe91a50812112417541a78b46014423f87650d6608bc01540b5884e0a9a028c065004201441de820d1f5e075c2b38f4f1e0e14ec0d382ff06c202d48ac420d85160192028c06500421ae4112822908e6168c0ff802101ae159c028947103ba37ca028c24b0d72104c1478acb041a1b3455d8a730a3a014428f948d15ae29444128a9884530ef406b81d71e7a0d84554908b1565089614581d71e620d840d5806281a70bfc29d822506c2069c8ac87ef067a1faa032c22901a636a40328fab00423fc4120825681a70edc35a8765057e00841de83cf29be034c63043cf984257dc60d43b7845200846db80651f5e0084757848108da0ef40ee8f0719a6390402783b1851e230a182c2bf044f194c11390ce845308a40bc806500420ec41db83051d190ede010817900ca08a41d886b3058a0edc07082d115190ede23a802b10da21ac409901d247a433c70f43b19fa23ed475a86b90b5211dc00184a11fca21bcb7287bd1c8e104ca0943aba88248f2114c2290eca1acc2d19485045f21dca2b42298b4605e403280210d720eac74e80211d220f4400194851d4e21b4b7284251096377c209828f28d22b2455d8c6b1792133c7308229045e04fc1b4812d0c9a2c4a1d5c6b908e60eaa1d7cc732bee31521d5c2bd06350c16adc8c66846f0f4409a4227917a1a420dac4830482194c16391f2826b194c09f4065804207ec854846d20be4a74a3b82b3033e089c0db81bb0446085485782d120da0ec403283af120a17ac9238351211e1d6c00c93cd0dfa0c1414c852d036a102c1d58003026a08da1d7d24f0bee1cec90e43ab9f9a3d445768f0880cb07ec94e846d004242bc82f8227056651dc85480650e361bf42f5928a840f081c1a040659a1e01941d587a10f1e31f21d5c0651a1e31843c38c5c836b10940da8242874713d42004389857e2a321bfc75315b10bf6284937e85af326c16b882f05f90b5e55982d715190dd60808340846f3a7c7e982371e7d0b6e27982da84575344115436588ae503a0a1c1432ad10b6e24a82da82431c84090433988fe1cd2082c03302090cbe159969e862b0f4490342578d6a095a17ec2d915050086a37802085bb11b4a4942db83c647aa158c09b1eed0a5697a84cc850f1e4c600427fa8ee16ea0c6c777031909aeb85826a84fb09f474c8f6f03863ce213ec15b1cf2071c734423d98de08f4638426baad6598c7c342498b3e3f1a121d2b9268e0cca11ec77d18e508ae87894d720d5077e63b91d918ea1e0c62b41b58e42559a0cac3bd18a9063613f82cd0d55058e55a8aab06ea0dfc54a4147875e0eac35540659a1e41a4637878918a9014e27b8598808f317c3718c7b0d421e446324021808e09f402981471d420af40108f4106c2077c7f0402184fa014c02380211c663a847d0950108164a947de83d1051e013c35e802f08da19641a28fdb0902230c03283bb1df23ddc0208162828f014c13e8047004238cc7d0802f051e09040a38f4106c2063477c82ff05b647520c6c05304fa011c0a38f411b1e11b41c885671eee0eec1368fdb0a7e09aa0a3c053008e09f47d08d8f08da0e4435e8d930cb20d140eb85470a8a3f6c7bb85db07765bc43a681471df20bfc14341478a8e08aa099ca6d0142))) (q (ReplayFast.packedGroup 6 0x57f471c44f188da125410e81ed22224bac06844a7809a129a277c225070d031e06b80c689db10243128402815301040dc8a710152114408b44e3856600621bfc48d06fe5782078c0f109dd133623a84731ffd13267aa957b1e190e9e7c580891e190a46001809b01123bfa144d249009a0104a92424d88263e3c04494f526fa3c44b2c8f58826f492404d4027809e00c420983d1093e42b41d3802710da21ac1488289049a212c80e87a9239a509c09b84c88997133c0a78cd489935c3ca7f44c5800638da093c04508d6123c20c816920161c7c09344bf82b632ba21ac3a503c9063e036849114fa4f049fb8cf703ce063c21a44bd80962cf42f2850107e112c635886b3007509e602094ed04f20c3a256c1b10356130a13cc2792b2d129e2738173a03a219c05c8575056e05ca252c4990d621ae401d4469800638e2093c5e50bf2049a1bacddd1c2624f4701433582b60cd21b5c59d1c8909cea42886b203a0b1c86692f084cf1ebc8f4424388d217cc13941e586d61d1c1ba41698832099a038c41b091a515427b85b50e3e01c425281e502d2090a139d28d04e5111e239859d088d129624685b528aa13dc8de8015210654f2174c48d05d1126e8ba92ed256d11e620c91f5201611ac8fe81390b8511c673980211ce111860108d9d2d363f8a22ecea700423a9222dce8100423a0a221d20903f3124403684fb09ee07e220bc53708ea194cb3487c70fd220dc007941c882b3a6c94e8e86881b11d452d948501364c647b7437f884a1c7a19dc00309320084a968fc0835306a478d42e9a49213dc2a1801d0b320ea40ce42c181ea3f620b6c3c90eba45da065cbd9168e0284541409180c20b040658090829b06c42d0814c823b1254030846d01aa4c3c99c912728e608841679153233a09e408e414d839a2b7ca5f40e18c4e18c487d844d238d0046008809908660384805863123a504ee239840c813351c4b72813b00221ac404c816d0042472459a814d1d2a12b413b8e68829b11dc0a6416d8022028c04cc13b00221ac404c802108da4724669816d000605ee7538e6b082239620b6c477057a053607082e92a8a4d0204cd547027602640018ea4813304ec00886b108ee000c04c814d093e21b44258ac91df90536008813b01320384205814d05da000c33f875d22b62a6c0bd934114a6189c31d863106762b5456d8ad10b7a1bb439495d50c050266001847701c200e4358816d03764e7c00e812b099e02643668fa4813300e4070816d273e013423b86b108160264142926e85471234ada94aa83b3168c22d414d8d8a004209dd471002204ec01091c903b200e4070846d19a60534056866d2dca10f417482ed009a0f4422182a31f423ebc13b8f2a85470bfc54d87532d163d420a6c4151ddd04ee7fb814d054501463b283048023004492f837e802304ec1bf80112662014209dc37f24be004409d86b906fe014488b8021000603841688a8d057a0afc753413b86fe076409d43fb9b32597209dc37f0022014488b802101c211b48e48cd305a204ec7578e6d082e078209dc13b058a1ad4546413b9f5e3f7c7a7813b1e0d0dfe00880e107f61ae43ae837e841b0b14106445b841a128222bc1bf19550fee0a6801105471d743a98f0501c2551c21e8fad05da0bfc15a8bf0829b10f41fd4011854600442da80e102f622bcb7280031e92053478080ed1fd60084a658fec829b5b940018da31b4a16d40708039029a45ec0f2816a88ab39cc5768e60889f1d34a2e4445809a4112151c2a31fed105620a8fca88873b1c72d8f07090607821dcc2a119e10a361dc828d05bd105e241847b1d410046b72803b24be00ec01088a1082e110c23692a103b247240cf8003088a113c1e880111e69113e32982bf2bf247cc7d18f29001a1c4a222c5370a623d0a221c0031fd9105e151803a882b3cdc208c0ed29950a8e0ec91c924be05ec07082a305d201347e68fb11ea20f44b45440d88ee588a203c4d7236110063068c8287fb51f41c743fb81c206ec0b686eb2e050f6e73c81a31cd10e9e0188b32821b169408643359ba2071c6e740b782b602da152c2a11e410a6e194832700e60d4a01dc2a500763f5a129d2f91fa900ee02e8ffd1fee11cc2ce803b04a60a6c6ee8e81286a43ac43688751cbe212c4009469099e06c41dd95b104260e9c738429b800616747c881cd270a38dc14d810d1c950a6e21294a884a7017475d825300763ff47fb833500ce4be4a3e829a84a7017475d803b1ffa3fdc19a92f904a60a6e7c8859d07b620a4ac58f11021b04346af4253a5f2109c03380390b3a11cc0ba9617050a0a6c1fd83db10521fa440282530efe0c3c1fe92fb0a0657a2129c47304a621ac6c2901d297e3d62129c1cd0b3a54546af8fb7006e3d648ba946d07c2003412943fd80725aec18743fb84623e3c25082c52b810f6e0e6847307b500ee7fe8ff700ba0fec75d859d1c9a00c4209803b1e3e510c1f38f5b1592053c267877f1e250fee7fb96e506690a76205829c87ef0efc97c8e9c87e7207c16f42a380724d041748f09054600740dd928887b70af41dbc7c701750a961528ff7066b000c7f542a59ffa3fdc15283b701c2550423588cf008a167497c9505099e11cc19a86b704620fcc23042a5883647d480585ed08d63fdc15295e507b50fce0d7911f1d71) (q (ReplayFast.packedGroup 6 0x22602c849901125bb40448413286221bc3de886b10ce21b435b8d250932017474080031d4a11d419c841300624f5c37b884b07a2475c2d584d11cbe02347388289015102366718cdf1d4a1fa49b781a50c9e1944452887d011a3acc96b80f10aed02362b284f709d6109455b4089882600c423a86b727ae50c443684991a4a017426783d109ae397c0b8877f038a39c202cc4990042023402c846900b2000c0468499004255e435b812d1bae0b14044809b14b613644394089811a000c02c80891bd6135c0d985011c75022609680892716048a096c0890d6e01640468499004255e40eb812b81ee026a044c6b700b2000c0468ca519421264010957907a237f404481cf1bad02260018059011a37f435b8499004255e4044809b2c86296a044cdfd0a6e0f4414595f91c35016602c8499004202340448ddf08ee0af40958e15062e393a095c05909320084046812b025a37cc0db84f3253a391c71181dd1c9d04b609584990042016404680891bbe11dc93d938b1c8e0af409e831b1c9d04ae24c802100b2023470280590932008404680891bbe0af41408e4e811301640468499004204ac0eb8e1507ea06c409695351be6022427a8e47027a0ae2096c12b00da01041aa830f05664bec5f5412b8932008404680591c0a016424c8021011a06ac0958e1509a65762095c49900420164046945901ae159c72382a72a6a058202fc2bf2bf2089c2b892c080b3054c35b808d09320084095805900be0c0c6af837b10e643bc3a884ee80b304ac0a986b7011a1264010812300b20b4409681b7253a08dc1ef8def067a135c0d982ff057e2d245828b42825b1adc23a83d1052204d46568cb1039e380202cc6b708ea02341e8849f10da21cc435884b21de40745648c871bde373464582c90a620b1410f95fb24b2378c29c800100b2015c32781d3036e4f5c94e84d509a2379c367828d1071048e35b808d07be0f4424c8357025a0cbc329813f067a376c17792c10a5e048a197c6b707a255f409a82ef87be0f4419e81b51bb504ae0a986b708ea0234177805f1abe21cc45d812b081656fa095c08d08ea1adc0a982ef065e017c6af887321de1d44095432f82a6023423a86b705de017c6af886d10260f44197957d24f90cbe020806d25ce0c3a177c06d0922023424c80210ace035c0638a7d080a10240df840b09ce127c436886b1096219c56484471bdd054e0a99319093203a482f808d0d6e11b401082ef1b960b44096840b28a200540568667071104b635b8475025a127a177c49901d2417c1774303893203a482f846d14e20bbe04686b708ea126401083d10606296c096c86d2b6e04b213cc06d09ee56bc2044153811a1264a2c85b509ee57f40a9840b23fa51442fe801d002a013413c86b708ea0a4482295ad0f990a466e684111b9d09e60dd817106ae04a4968852a82a751640a986b708ea127c436884b011a2b241ad8dcc82a705e41bf412d86b6374a095c08d093200846f293ff093903de13d8a5a811b03dc095812d013611b4001841309320084260829104aa0eec0468fa7253a0acc0dc8f4709a60d847f28495043a0dbc5fa90a517e5023624c80210006104c147808d1fd904ae07b812b025b130407b8003082612640108ea71e3e2b2477f83572a023e9a095c00308261264010856703ae130477f8aed1e8d03de0a984c10932008407b80e920be04b423b845b1d2216ac1dd812b221904b624c80f701d2417c209812d093e21cc43590ef203a238424c802108b60f8c748412d893203a4010841305a204ac15e8425150904ae35c849900423af207bc41302f2126401080f708ee04ec67695e1025903de01884130932008407b849f27ae21b443584cf0fd2407409588e1025904ae24c8041037605c48a8812b01d62384a0e847081ef104c24c80210d7203dc0968f1f15923c52096ce6108aa135c0d995fd1e4a3ad207bc17109320d5c1b4846d20ca06ec02086b90d6200c420981790042109475e8f1f28d20fa426785cd065e04b4095864b0c820d3407b8d6d2021054e13c84c9098201b4209849900420bbc239815321be16ac439887521de20041d342ef8982132413c8413093e21cc435887521de219c40082ef0b560e9e1dd91e285df01b424c802124923e2c28f84250b3a0f641de915c84f31324260849900421ac435c82792632133213cc06d0826126401085190b9a4c6428e886d10e621ac43a8829109643bc4008ac90a3e16ac0368413093200841dd81b1291606fc53e918f056e0b7c14782792b620bbc3a696f10cea117c15980a11dd247447984279856e0e9ca6382791ea9147e24c80211f251476a8a93791f151466018841315ba0fa4426886f26f2054a264c4c100da124420984990042132228ad5df26dd13262b3945903ae031c06b840914fa139c0df84c92a16111a260c03108260f4423a86b728620ce49eb886d10e622ec40990cf0dee194c28a84c1106d145640982bf236e0852289c0c717d5140e35c8fec84eb09d433742238d723af210ac2150ffa20dc348868f0e6e16f443042158e2a1c5c34941078b6a085411181070b2513be70a8e1109de3792280cc6722be2b92277c53109dd13f6b6691f68607374470a84c308ee14dc163830289f70cd47088e010386376a24ec05f2a2a580424e44f58816514c71c44f38006) (ReplayFast.packedGroup 6 0x5c92f8027002e041c7fd84a5119e520c75c812190d607341914107804e041c24c84b0820f009c07085ab0932022412440e1802e12640084089802e10748fa900b00ce038430d90fd0a0a57a2013d331002d00960138bde802f005c04484c50006022400b802524b6389a044c0250006005c0448fc1020e54840018fe902f212647d2802f051e0484205900b08c217342b284730b3a1294250886d100a4dd2090c0031f4a0a3c7f484990242117411a809b04aa04ac2529027221504ae00181790932048e2b2846082430a3c017800302f21264a5284610aca1292083c0250006005c0448fc12a42000c00b80890d6e06447d24089804a000c00b84990042022492d8fc2811302242f5929d20be126401080250006005c083835701d206dc0bd804f043e102c80584171e69041e35b8475051604aa044c017004a496c04440c781ae4e22044c6b7000606447ca40598a860d0200bc025018e005c716846b0f36031c00b80591bba009408384a51c8a52140bc8e2d197211dc0448e4b06d614c443597110245041e06380170112392c0128e2d197205e423c4089818e005c02c8ddd08ee1adc04482731c89022602c8017018e3774710848d0111031e02c8017018e126482f80e9253a06dc0108c8d004a37547178dfb08ee0782063cc8d00b212640108017018e04ec0128dd51c5e38ac35b8272818f32342468499004200946ea8e2f1c32022635b847717b608241ad85fd009a4864a18405980b2005c0128e2d08d61e6c02c80171c42009400b80591c5a106c8018c83296e392a02ccc8d004a005c02c8e2b0932008471786b701120a2c705827b2909022601280591c5612640108e2f0d6e11d470c90cf17b61ebc2fe8873053a320a02cc02528b2382c24c80211c5e1adc23a849104f2296a013cbb117f9005e00b846b0f36005c022846b00b2009c0bc841b201647d42ee85ed2cf205a4044848f12a2185c38f850509fe0484b88914906a208143a490bf059a0c7c1cf907b2a7e1264074823901422fda044c017004e016406381790932579c04480710395022623b88e1203a21ac04481910279031e20d900b0b9a05e46728e8f005e0a3c9ba88031016414c43990cf1d7211e425294851d65019615f845a804f005c90d806d002e211c02c8017004e12940bc8499046a11ac248841b2016320c90491f50bba187430d812100760d4427f826b045e08f202ccc8d002d009ea8b8017804a05e40638017004e3a6c23b88e1203a21ac02c84a529b5016600b802502f2031c013805906763f5202cc017004a05e406380271d3611dc470901d10d61f3445d86b72b0a17f4a18840b23f9009e0128499004211b482f929d06ae0acc59a80e9036e009ca4080591d3a3bd479e940d1fa1016635b805910d6407491e838280b3521474c84171e71009e012849900422cd4168848d043a0dbc01380591e79009e012802710d6407491e8e57082239a2013c499004e03a202cc36117ad009e2469431081613dc8fe860d020d005e01280172632052c02c84a500ca357a00bc0c7004a12640108017025a009c7e8948510da20a494e819f29ee3f62096c0c7004a11d400b87c5004a0a2c2064027893200840598025004d031e01280c7025a3e6c74d82bd051e013c1169716825b00940a98e87093200847ce86b70ca6175c2fe812d084a47f20a9c025181e0a3c017849900422cd474e8477009e5adca1340c7804a031c7cd9319094a06440a540c7804a1264010931929022fac2fe80c7002e054c7ce9585117621cc2064153884a2fac24c8021018e0a3c24c8021290206447e88f730b4a5214439886b21de219c17082b707b1005e24c8021002d052ea958fd4827b52147d9412d802e52047438f991f3a3e7c2d183aa80cb028c24c8064811352147fd40659f9e019401d40598932028c7e785a30075009e98c8e9c804b0164012812d06d6009c02c812d094a0094722948510d60f4409f864d0a62000c71b80891c9611dc091412d804a01640018e37011254b47254123891e183c98f8425094e2db2013c059093201746ee802580b2009c2098123009e11dc044812d0826013c23b91830062104c78f83e90b9a000c358824d027a0b64a0887bd10de50aca968024827b013c23b800301721f2480e87bd10d65044a158285253e0092013c123009e11dc02c8413004e04b62529182804f048c02c808903fe3c7ca34803108260fa437b847700060f440968d971b36135c2688efd27163d148d1849f004e1454436412d893236bc78f94692a5a371caf084d71e21048e02c80890932017475c800308ba048c252812c8247126402e8122825b123c24c805d0062104c1e884250c1e4c7c8158b6d0e3e0e8c026812d0946555486d886b10de134426a85cd0f7a01fc142929f0c8e12ec284872d18d2451c0a58d190b96594a096c59d0b523ada091c0032c421172078c6c50075022602c80890d6e0f4407881351c8903c60448059093201740018e371bba1adc23a80f10246102ca2895fd009a384c6c69044824703c402c849900ba02246ee943110da21ac425901d15924964b2c8df081e3022402c849900ba000c71b8ddd058a1adc23a83d11c0614dc078840b23fa17f49d240f18d6e022402c849900ba0dd40018e37197232d4a18886d10962b24af08df0811b007402692bf2225))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1a11ec0031f9908e60018f6c846f000c74b423580063bba118c0031afd08b60018f02844f000c7834223800637b210fc0031e11085e0018d08841b000c76a420980063412102c0031f95080e0018ff083bf000c72041d980063fe20eac0031f0d074e0018f36839f000c76341cb800639b20d5c0031e9906560018f4e831f000c795417b8006349a0bcc0031e9505860018f5082a7000c6ff414380063d0209fc0031fbd04ee0018ef8826b000c719412b80063e82092c0031b2504860018fe0821b000c72140fb8006383a07bc0031f2d03d60018faa81e3000c70e40e180063d8204dc0031dc502660018fae811b000c72d406780063aba032c0031cf9017e0018eaa80af000c745402b80063a82013c0031bb100960018eac802f3ac4001c017004a0efc015800300ca005c012843d03fe015c24c805f004200e4236953901aa51ccae6809105da06541dd8a96804b005c21e802b00ae009424c805f0042000c22e806726623ad40138e6107fa09b4238402780ae009424c805f0042005c015800308ba4cc475a80271d3a06bc26b8223057100ae02b80250932009c00b802b0132116a032c057004a126402f8021004e005c1fb8fc280af0f1c03286b7002e015c99883bf093200440128e7f0b560e32032c0570932005c00883bf087a11d40128e8500ca054a02bc4750932005c008809b0d6e03da015c499002e004402f81790042355404d8491007211b406a9473023a063c21f402580ae005c015803d0166017c0bc8499004200442f582a1087a0b44b73929d05660a5c8b6826500460064896824719ce0494a2e95532a96206432e808d0c8e186499884ed0286142c01240578932017c01080b3002e00ac16882a10bd6015c01e8179058a10f4b73929d05660a5c1328023003245b4123912d19ce554c40c865d011a191c30c933104fe16ac5ef408d8e5a146c288829480af005c015803d0932017c01080110136019c998929d0566015c1e885eb225a0a8400c956b0b760494673945d1032552c358864d2d9e421409f81df1f19015e24c80170022026c9988477004e015c046402b81e20384358802b03fe02cc24c805f0042009c00b80fb021a03d42d5812100ce109c09a81cd02563c542dd83fd07920eec25c413790060cb2095c477025504d624c805f004203c408680e10d62009c07a8ffe825b298c5c44121805616ac08680f1000611dc24c805f00423f940e682bd01761f2c1b1948a821b03c4070800300be126401080172662140a07dc0f101c21ac4001805f0932008401380171f864cc416040f18d6e0386015847714b621cc87782bd230d015e24c805f0042009c35b8f728057126402f8021004e00ac35880e101f603d47c986b70057126402f8021002e03ec070809b00ce109c07883d10056015c11b85310b3a521412082bd10da21cca678829102643bc26182ab05c60e3c76d8373070d015e24c805f004204d47b3402b81e20f4423b849900be00847b18f8b058a089cafc92c104120d6c29b85350736015c015921f03a903c624c847700be00840138f73011b09cc7b7405f802e1264086805d0022000c1e8802700be3a04752842925f2110423a86b70ca6296c09f88731d6622ec151405f80be03c400b8003026e02342d583bb08ee005c01e84a110ea200409082a5029e06c4109412180060d1c7f1408d811a11dc00b8003266251f449e8a5b1e8a04ec435408d88ee005c01e810d011a04b4152814f024206b42d58a5b09ae0e12046c017054211dc086800326623bf42d581b1127a296c26b80351e8a21b44358385109640740a783eb0fa644b42e69387011904de25286b92c5d04b60018fe31dfa06b409b4121802e048409640f188ee005c24c80110136109c9988f8925f23e3c162816080bf017c24c802701e209bc00b8499021a01740018ea5004e4cc42528eb3290621b440992f9219e1102095c4d7060d03c60bd805f08ee005c99884a502564be407884a110da21ac409901d2ca2433c7fd412b802e04ac090c121290505ee02f847700060af40bd416d8ea605b20bdc3171fd504de2d29483039a452c8a2405f8932005c008809b021a01747408f6525f208c47c7806708ee0f4409b805f1f1105867c88153802e1acc0ec414b8b6a4f82086c027002e12640088f7100063f0499883bf1f9e3a6c086825281e3005c97c84990b5e03c209ec1f1098504ee0dc901d0119041e1d696e881f7038400b93310135021e9e18e86804f005c01392f9027616ac0838499004e00840438017000612947f1846b01f6520a083c003020d021e00180270932005c00880870042041c99880612b42367406a8216820f04f4013867f0932041c22e413d820e12640138021002e004404d800308ee021c2199679240a3bf426781af223e118209dc499002e00441788026825b4cc4785412ba6623eca083c01725f2009a044c08923d1009e00b925f002e009c06a82d320b10226a99963c804f005c92f8089004e038404d4089804e000c7f480030b56009c00b84751d4a1adc6af810d058a3614436887310d63f8c7a2808521de407492c9045037e01340008007272a3bf40d78433240a133c08a814f040643f414282e4804f005c083925f004d01961628064804f03840138017083a12647c48f8f0b3a233c04486b71abe00ec1068e80820f) (q (ReplayFast.packedGroup 6 0x12240598367090200c402783d101b612fc0ad87c70f921f2c41487e910961ef41b181d103ea33fc7698d031d8a546cb0d81a526de0fa40798d63293907d6240803102b6484c25f87c910b21ef43e3884b0cfe4f2c138903b2ce107462078ed31d8a3c040d2959e81b71204018865907120084244941508ca0d0406d81d11da63404a26828f025e3b820e8c6590042119424483410a5e0e2421b842881b7013c2078ed31e0251bc1e083b11dc102ae0378021028207d4051806f004202ac26180db056e102c20f81d11ef10ade06d86590042119424483410736166cb7c83991ef107d605580a300de036c32c802108ca12241a08389282a0e6469b8f791efe04bc0ee8f5e81b7196401084890712036a055c06f014602cc055840b23ad028e05182b700de07d41bb802108ca12241c486590b663034b04840b087237ac6f28de3250a070c3fb8df5034a560215bc1f5056e01bc0518def1bca07342d08531028e1fdc6fa837b2b3d0ade0378389004212249994263ac520082051c0a303eb01bc010814189120e2416040a380de0084232838901460ddc2d98c0d2c12102c21c81411c1a37f40e1957a828300842328389181a102c0a09390814701bc01080a303ea12241c6865908ca02cc071834101560e6470640ab8cb200842328489068214bc1cd859b071a0e240d780ab0b9a0e9c33980a104c60d4490e83bb16d107d62058439083e38d49968e0c814701bc01080a3086e0e6a097c2b30809028e037859b004219641c4848908ca0d0429788f31092221c26b91dd025e1562037c1f504a6122477980a3056e01d4059846705823dc40418fcf181a01bc2058fc12c6205043dc42c188ce0394a7441f5858211840fa42c183ea0adc1608f0b08ae14c421b86c109123b64a7c84e708ce2db42148efc85830adc0fa84570d821224160931308d214c47c442c1886e119c862859b05823dec6a48d4d1f122db4240853109ce061a160c43708ce135c862815501063f8c7fe841b16da0f0428583c9162d07d615b81f504f654b4148847d00ea0ecc23841f5856e09ec146848105820c1c14481f5052210945b684e70a62167c0c3c4d707a2013c47081670f8e1f24414884b106e15648ee81871ac507d615b827b051a1204239406f883e514403791fd0c2a124c38f84f70b66582409c84bb0d361a5c2c98dcb11ee07d437381810a4a1c04295447588fa11ce20784719592238c4244429890200c41e8804f081e10a43dc884928220fa414285cd2c26191432585fd0c161cb4a30885710ba20dc3e7864d2a5202dc1a08cf324e911a62078429272111568a385ef0c8107460e8957a856f0adc71682b708aa118414b4455856e391422a8e3700b60a5c6f884d72dba115c7094141886e0502230c46708b71b0434e445781ca115a0b7c0ed0342070c0b744578d825352229c0e327e50ade15b920304a50dce1e4875d16e105062d98489181a11442298140856f480c1b9414180b611f480e8855269240a40df82b702810dce22a801104f60dcc13f416d84fe0eec0b6828886e70a4447884d70f8e20a4009828886870d0c5c542cd8b424fba061c41f0c2e119c24786c10c1e2db4a9692610a1219246b682cd01861a9a1a3c34706e50e560d6839488ab116c97c8e2d091e107c233845d1c2637c472685ad08aa391427b85b3181a47f434b869b068a164c22b8e0288bb119c2dc80e528c5116e97c829688ab4cdc8fb4447aa020262131c26303191106a688311068110fe2319282885311f41e988330c9a4a121d6c01104dd0e06360926108a612241b3c60f06ce5332085c6590042119424483410a8e0ddc1c480f903720e04085414789020e2480e8867017615e415b87630759042ea7681470215109e0e693370fee522a098c13110f241ca20ec2bd0195106e2448421260502260448ed2882f130c1408f74882706f4a27440d8f8e411219ed0e5067a49621a3c1c3068d01662438058820306e407c8197020253b2202c5450a8e178c9cb43fda50e0c4c38791da87f34dbc3e3937a87ef004412a43eba19e03da1f1d0cf01e90f7621d94ee80771ac485c803a87b337c45768e0282e712040b943c78e4212f2119c1b304650c860258320822f06e408b40b7890202da0d3c537034d0e161de838485d354b4174436588be0d9216dc53f05b50eb61b5936086df0dbc9d643ab95ce00821d3cd1f00410e461b7839087371e54010437786de0dda1c7d69100410e36812802087131afc0104233806a08ca04fc431013d0e160d983dc84d3099492b82688707176c81e4375a47a03c21b9c15b04e50dbe232802086d71224010436987760b7a1adc02f009e0a3c93c4347839a05e219ec1c302850cee7ba86b5058a382c7ba923d077a52f219cce091ec63da402795dc865f1ac400183f8832707c40d540038006064a196c0032ac10c8e001964e8637000c5f343178006558a187c00319510c1e0018db08607000c7fa42f1800634a2177c0031b650b960018d9085c3000c6c742d380063e12164c0031b6d0b060018dac8573000c6b342a5800636e2151c0031a850a7600185b0852f000c71f429580063eb2148c0031fb90a360018fee8513000c7fb427f80063e0a13dc0031e0909e60018ff284e7000c7c0426f800638f212ac0031c51094e0018fc8849b000c7de42498006) (ReplayFast.packedGroup 6 0x504037816f08d60d6409c82b50642051c17982f5063a0c941e18162828f11ac1a2865f0272049c092814682df02cc0918021028201bc1fa804508d60d6414d83450272197c15a82ef028f48b407f8b3c824705040379331028e0c6c0914147828e01bc219803f02b301bcb3c805b08fa05cc0b781592cca05ea0b9c2f12cca085a0b7c06f2d3205020a3c14100de11ac010816f1b5e051a0b7c02105dd0596231845a82a30a8c69f969a828f10cc01f834507de04e4985414180de0544891842b028e0504037900b0bd206cc76c4141828e01bc0a0925b1f11050603781512246050490184c302ca385c78d8edc82cb01bc0a891230282130c215920302b6059444391f5099e167cb0f4165a03a406c90a8bed1bc905060a8806f085647d426d900b091205046ac8d5d04863e420a0c0b300de0544215848902ca05b432c838d24fe02842a3814082db0f243ae83bd0ea6443a0b2c42b23ea402c9b285e90912137c26d84631a9e05920a3c1b102da01bc0a89123085647d490184cf02de05cc0c181bd028d060e7ab8a8b1e1d051e8f880b303ee0f040c18ec90386051a0c1c5ad02aa05de3a995aa82e737bc7248e010b5a0f040e187e7242905be037815124061224215816e82db06c40378151085605b40b9806f02a210ac8fa84df09b6402c92d8463091236f46df816482e701bc244816fa3ea133c0e692e12612221c448804f00b64cdc40095811c7505b6901815082cb451cb46834082a301bc966815102ca008413f416580420594010828c82cb020c13d415180de054424784190e3e4be407d830f04de088c022846b23ea402c0d78169099e137c9709149110e406cb46831682af06940e74151804209fc010827b051a0a4414481af039a560495d934881931f3c07940ab837e02aa03fc0e7002101be037807f14f601fc064806f00424e2c0d58021057a0a0414441498042094a064c02100fe094c064802103260a3209ec0b3057a403c35882a8819301bc0b880c903760104008802101f21dfc94984cf09ba0a3414b82ef0a62013c01891470512167c3a9855928be221c20583b316da123c30784e702e5028e821825080ff028c0109629014601fc03780b302923dbc085813c8293028c010807f00de02cc085827d03ee2b0c05bc437028e0e32051c0b708c2028a0a3c3c907760d0a05bc25300ff01fc13180b68237178c16e40b780fe118405b40db838614dc0d2847d0236560414440b784fe06c40b640ab809e103c584934880ff01bc05580a30cb200842328489068214bc059810b03ee0e2403a946f086e030c1cd83c906ca166c2fe861100fe02dc7b1940b1ef102de027848102b602dc0a387c9110e216460f8f7f095a598203fc39b0b360e2432c802108ca12241a083650a5e00c402783bb01b6052420792c7084631443dc86a300fe0b6460a41499e863f9c1e781a30ea644ca06dc3bb0736166c32c802108ca12241a0852f00ea02cc24081cd2a52051c5d187cb0fee225c108857900f21d8c5c28b190755028e055814901463e2402780b70f8e20a47c896ef29ed028e03a806f0166028c3ae80da829302ac03a806f0166028c2338437218a0f241dd875d0b36052406d81f71ea63ff40e18753174d036e2338437218a1b0402081b926ca5c0406d811702ee148428b8545282e0d942a3916f0c22182c373825f02ca1c44b79414987761b0402080b3039a54a43e583630422083c0a7819f2e025bbc06dc04101f24d9408b9293282e036c1b240a380de02cc07480a301520d1a051c0e9015207dc05140f387a24792055c06f016602ac010838909124ccc08581490042122403780b302160e2499984ad03ee03cc70083bb03860f245918a6501422e2a079c6590042119424483410a5e0eec21b80f2821701041aa82b30215052609e8e1082830e241d3909b06dd03ce1cd859b039a051c8dc40db8c1649d2055c0ab2406384c90184891c8a16840d88ae11c6e107c21340ab852e02ac1a3828d04fe06ac240853b034a046c1d78288815701bc19b84cf051a09fc0e685a103620524a4540a38b7609ac533406f8146098c03740a380de00840a080ab0146036c7788ed12a5207343e5836315fd036e05580a300de19641c4802109125054232834101b63dbc07983991ed503ce2408d33009e0f4c89484c3025e059c7ae40db8156028c03786590042119424483410712505404180db07323efa06dcd810a5e013c1e9847d02de3ce409781671f3102ae03780ab014600842328389181a10e406d8ccd1c15036e0378021014611941c480ab181a10e42d996091c4e016c23e83771bf659946f440ab814601bc0108489071202ac9998de8815701bc010848907120b04051806f0042036c0558439083e389a055c0db014601bc0108489071a038c7138e2b1c1638c499b81af0155036e051806f004212241c4865908fa016c06d840b0872108c7158e0b0ec64ad40e685310b42226a06dc0a300de00841c680e31c56382c71892b5035e4aec1d740ab8fee0eba051c06f04c601bc01081410156028c037802108ca12241c4865901b63b5c1a080f31d92070c0a883991df50546018847d081e431c90985cd051e0b7477240f38cb2008423284890682342c0278389282a19fc0c1812f02a20a3c1cc8f0f02ae3bea06dc0ab014601bc32c83890042))) (q (ReplayFast.packedGroup 6 0x3d2041c123060600041018481010602640558195016a0b4c0db91c903be00bc14780db008203e40b881290482238417d80a281b7048c0418099060602d416980ab032a06dc8e481df009e000410184810166089c0d982d1057a24fc0b340b58246000410181cd0b42522c19587f68107048c05a8123015606540008303040611b494e82b30a62067c0db81b905a6089c04181cd0b42077c19f8205228a096c3fc40b58902000410140ab824600040f8820280ff2044157404d82aa4bf4341400180e2048c000830304fe0b1c329807f052202ac06d81ab016a0a5c02690e504a61f1cb3c91f504f6133c0d78105805a02e60aa8126816b02ac000807f0522048c1818653058e01c413f854321ca1f1c40991e9052a548412980b904f602d414140b99096204c04281af09ae00d48ee81270b9a053c1dc82fb265e0462055c001015610f414b40ab800201fc148805b07a6048c1818653090601c413f843104a601341fc81aa80ff01c4000827f26620a5c091830309060b1c02780b90f960d8c329807f05d206fc303828880ff013c0918303090606ac964800f02090136989827b00824e5407c81b9015500de20783e88003496c038803709060b1c0269331000201fc3e380b921ca002412b812080ff0acc94e80390ca60b1c24180b302460b44409884b00fe093415883d1020a050c0dc813b09ae477481b8bdd0b9a08fc134407f85664a74329848321ca1f34877816b00fe06e421e82a10bd60cbc1fd801882d74a740cf82c70166048c168816a800301349988037058e120c038819b0f8e02e487280bb042e0004003824d056204ac0df8543219e4e4c40a813b03621f5c203419b858e02cc09182d11026433c07081b102d70eec0b2c3c9019501360b28037058e120c059812305a201c4074905f11fe03c486795f9102614bc0264165806e0b1c2418071016601d402780e90172417c3e3881307d6120c163804f01721f3445d87c710261f3c059812305a201c403a80e911fe417c329886904364dbc2998165219e01d40c780e1025649ec989809a82cb194c16384830166048c168856507ea13dc2128a8723fa13ac2fe88830d2a1a3c47582af072e1ad43b540378166048c168807105a6081415e8037266203a40ef905f01320a3c03eca69271e29fa01bc123057a0f4403880b3027e11f402d90290f8e1f2441488130f7a05940ef81c3013200dc12084ab0f560aac22480eb06ba01f401c82a5059211b42a18283033a066c11381ef03d2067c12d80a102d5070e09182d30566070c11384d703b1070e1aa807c82cb01d481d80e920be0262029c5ad2c0d013632982c709061f1c45b80b921ca02ec0268135037e123427b84092b52014a082c1c326de0eda03fc23909860f449b7407d85a604fc3b4819480e307d403883d10246041424695fd00fe013c03e816506060654059846d05a2110415e968b06c202641598bd682cb07d4091807d059204141bf822680fb01fc08284f7091a01c41e885b509060b1491e87c70f9a22ec0b2807f247a1f243de87c7109601c4018804f020a0f9c265807c82cb102c8fe85fd24fa1124297963b0d2901fe08295fd00fe07d403883d1024615940ef8211090607140fa807f020a0c3c0b2837f044505963e3812303ea01fc0ef8483020a1594afe821100e247ec205844528a1041603f81f500e2048c08281df026a016c20681df058a204c1eb8153052e06dc94e92d501e104161e8810503a2120c91e87c702ca103c09d938b038a050a0b2c04f03a2120c91e87c910b2083c3e3884b10260b1401883d1263a0fa41f384d509a2090c0b2938b036e082457487fd06ba0aba0b2d23d0f8e059409d83d7039d0596059835702c9090e04d82b927161ff49b7818e83a3089c09f840f088e02cc1ab8302820b041423a813e820b013c1e8923d0f8e1f244258ac9081e0744095835b051e04120e8c81307664a740db82cb028501c60e8807108561de2038c1d1056e048c038925b060501c6235925b1b5e01c4a90933f05220a5413d83d30906090a15bc1d100220a8e92d829684e3013c16294b083a307440fac4370ef107460e883f703ea1f1c409825307d6098e94e81b706464f22029c48d00a5076600981d884c3116422f834881fb1c7c0ce80fd003a0be43094243809e059a037c06f1ee5085e19e82b08423054c9988178841f1c5c38c83ff05c907d691e81d083b74dac814828d26620a420e8c06f040906a623293a90d8617ac92241838246392a0bdc5370a62054cafe826e82e717348aa826082df0f8c101416984ee04ea0b2c303035609dc1484157835e055a0acc2492b2a074a0a8c0f7049a0a3c02a96c2828f1d4c62c4141832203da09ec18f025614dc46e413988fe57e2093c08510264cbc08a412380de048c09385b9087d049e03780211b5e048c09380710522004409c412780420a3409380210356048c0378011086204f4b3c827a827b06a414b412780de048c0938493153a076c2a191072d35049e03781230042050414682ef1b5e0a44240804508d6354c24784190c2e05a4093829723ea0a5402784df051e451c8a492750c2a04f20a0c06f024600846a98139852e4d4ca908294824705040378165028201bc0a8814100de048ca96812505c25a6a091c12300de01142188158824702cc09180e90042) (q (ReplayFast.packedGroup 6 0x77c3298027092a44540208153095a14dc1b094cb0fe22374075813509ee01b4a2984090b8e00a2078c2a301e2088c000802103be11fc298825507a2009c329844b0fda159c07d913d02a60d5415980ee81e3000401081df0546095401380f1051613f407d40f18546095401081df08fe14c41e880efabf203c2007c00f01de06aa027c02d009d03be00081cb02ae07fc1108153005a055408a87d71116562c92d81d2801f055c970888720364c5c00780ef00424bc40ca40ef82ae4b84443901b262e06aa073c001011a135c11b40db80023aea064c00124be39e205dc48b03c62f942db86ad2a9e5bdcb4482cf0212143c0a540b586f24f22059c0d908ce549a054c48b01b2119c25b408b88420a9a041c43905d9014635a805080e308fc15980430bd61b1a027c15502290006059812305a200040ff81b107760f2420e4049a19645aa01dc28f06d10006000803b01ca01c4024804f01065a3c722408380020394b47800101ca16e40388123030653543778e4d0eca167c1de875318f257dc62c404f800200ec072968f009e48f43e382c50906000407285b9024602cc16888ff1512194c2a68082809f013c000845d01ca29ec03881230152022c05a8f111fd20f4c23e8166816b0004055c0e52d1d02a60008a7b00865b54b358f111fd23fec8948f5881175a3c7db40838eba2a4202dc7650b3e2f4c53a84af179900ee041803b00b601247098f65009e0a3c5f486b51f21020e02d80012c52542401d8049058a120c32980830d6a0ce418281910eca3842041c0a907a23dd2037c6b5032100ee000805b00922ffc03784c301060acc94e85eb2c521b0c01d819f0cea166c3a682c501161f1c94a923d1c21022e1f684c28107130c29b8f7100b6120c024808a80df00045ff805b009201bc29880831ee2120c045c3d1254e384a041c06f0aca0004059812305a22ffc21b805b00920acc2f586c306aa00ec81e8675248e166c32d865d2d9e1d6c847872d2b7a4f3432082990c32100c273853109060b1404180898d6a1d9461040839c2e3dd46ab8d5b030e3b72037c00100de150c6a38d451f121b0c097406f80b60b1403782b30002119c059812305a22ffc21b804907920cec7c484870b661a74a19805907261ac4050864d0106385c1bd83bd168d020e91e82710bae1f243b185fd10b2163c8fe84e727d63dea037c00108ce02cc09182d10086016c058806f2c521b0c01d82c7214a028c7c6406f8002119c02180b102da3e4202dc1231f1e048c02d8edb01063d9c159835509860004b1481f11f15016e091800101063d9c02d806f07a2135c7c782b30bd658a4361803b207a3e2c33a859b0c9a1204298874d2719020e09180491c2a013c000828f1f1e58a47c58f9309020c2202dc123000254247c7404982460004071917f2c1e039c05a800101ce4efc0248f7b010600045ff80490002039c7b291231db2062c1e48f91250e1d741de82ff0115012600080492a12016a024c04907be020a024c00122fe0acc241804901ce583c9df8f791ebe022432991e92246206c079805a8093000407384392c1e4efc8bf85cd2016012405d80ab1ef63de41598531036a3d7a05dc00101ce583c8bf80e3024602d62338f8b1f1e0acc7b382bd1f26077414081f31db502ae00084390b9a402c041c47d00024efc0738049289e067cb0780e302460f24055905f010502ae00080b3058a020c36182d1014602a67c683c51ed1028e35a83bd1835020e7c48f910d6a1d942cf94f70452515a02dc00122fe039c071812308ce02cc7b88f7305663d7459a841723d229c440b8ed1107e0e147ba404987a20f4c7b5403b886e06a2005c6b52b1d000601d800b01460044000808300b602a40dc929d058a01042418171009203bc18f8101037e02ec3e38813015502a60418483052e0124329923d0192094a051c0b30076002c00080a901d206e407c8083058a120c051828d04fe076c0ba86530f9e43dc0798252814702cc01d800b000202a407481b901064a7405181b901f2010496081bf02020c7c0ba92888077000401d80b50166048c1688083058a05e41a381f704e6069409640b58016020c000805b802202cc14683ad06ae48f480b83e28077064c041803b058a48f492c929502a600440ad403b8106002c0a687c710260b2c05984c300220d5c8f4818e8017016c236803b0106120c05982c50016028c94e905f0566067c0748001067e02d41398239041a14c41e8865323e6096c00483e4816b016c04183bb0166048c01d800b01460b4494e819f058a0592051c08301c2053400080f4801700ec005820d000209cc0ee81d48017020c0a680a30016099c3ed400b877606c4041803305fe120c8f488170f5e20fc3e6838b208a001c00581190a9e57e2051c0010459016e01d808304fe0534000828c8077020c091801100b60a5c038803b051a0f3414a8083247a1f3c241952104a6194c079405b81060b1400880a30016013c02d8223026a01c40bd83ad281a054c0db929d036a03c2051c0db010641143e382c5024202d40514121810641143e388130596036c04190450f8e204c3e7848300e2194c0bc80f324b6098a051c0a3031d036e04190450f8e204c00881b7253a01c41f1925b015502d640991e9010502ae04184830ca6433c1ba80c901ed028e04d8071281a) (ReplayFast.packedGroup 6 0xd40d7815523ae02e429885a125c20aec44585cd0f7a1f5c027810f000e0becb6f807b037e0a1412780cd0132138c98a4053800a008402e802100490036002800d014e0294009808d01ce019c0148053231254b402f40a5814a03b60078226814b029c26b80ed25e6029401480530fb2003c05cc40b0229014e01487d900a6069a053c1cb032a003e010805c801b001400681cb039e135c05380292626050c98c8179001e073a053c00d000a02940e5400d800a00340148013014b088402e400d800a01d401880a5001a05548c487d90816126c2d69607002e514c13c400d800a09dc1e8800d01190296002827707a2135c073800d8276194c98c8425045a48242d0847f09ce4a02002c08701ee052411c800d099e029405382550362081412982c70592194c3a89593103e074c4098355206e08d400280b8814f571c11b40a58566094a043c1490496021c08c8254810f081412582c9028100ee86782bf20a6207401d404d85fe06b4019828f02aa021408782510ec200243df807a801b08e40788255010e029411a802d02aa013407b828f05fe02141288009001a01ec3ea8112810b0554404880b0ec21f0408980072d850136078825502aa09241dd81ad005a010c129802105660b1c10286530b42084c3fc87fb010a204c3de82ad0012003411f804c814b08e404380a50292056410240a581e2095402081b922de03e443c814904a6081423690e7253a098412f907324aa0502043c0ff046a08e4078825502aa029404383bb07922bea052c1fb046e1254052408781fe08dc24a808703f602960f68543014e218c0cc8197014a007421a81c8814f150c0f68495014e028498d834081ff03fc11b4087846e05140f68543010e065c8748252828b08dc98c8235029e08e40e981a101da054207fd11503f5021e043819f046e125412980f108da08740a4820504622d740fd8543222a13c41a084a9020203fc98c865b028a143c28885db057e032ca2490070c8d05460a88cc1047905460788255049a01541e9802d0ff21fec04287a90f7a08fc0a880430099021e043823883f708e40e981a501e2095411c83bb03a60c8c0a482052b26194c16582bf0d62414c03f8253103a1d3401d81fb01ed096612c8bf2859308f435a814904090b1e0a482bf0409021e1e0823c8003000404342c58002105215ec00107b5070600081c085730004a7142b780023382157c00119c90aae0008cdc854f000473a42a38002377214cc0011bbd0a5e0008ea48523000474d428380023a0211bc001046d0a060008e6284e3000472f426f8002330a134c0011cb9099e0008e5084c70004729425b80023312121c0011d4d08a60008e6884470004739421b8002373a10bc0011cd5072e00081ca84230004663420f8002399a0f9c0011cdd07c60008e8683df00046e941e9800239520efc0011ba1076e0008e8483b3000473c41d1800239c20e6c0011cad07160008e60811b000404641c380023ad20dac0011d7906a60008e8280cf00040334065800201920cec0011d3d066e0008e9c832700046ea418b80023a8a0c3c0011cfd017e000805e830700046ed417b80023a620bac0011d6505b60008e7a82d7000475c41678002373202bc00100ad05960008e9082b700047474157800239da0a9c0011d2505360008de082970004746413580023212097c00119d900ae000802a804f0004013402580020092096c00119dd005e0008016824f0004674412180023322028c47f00a10456a29820281e3004c00880f1022a048402e812701c2026408e83bf01ea22840f084fd031e0cdc04d41278072004c008812100ba0354236947301220454078812705a60eecae6843d044e0bb417f84d71861049e009812100ba433c40a88070fae206c32983d1022a004408e83bf114257e4079832d066e10f4116914d050a08ca091d5cd00250486902811501e2046610280f700260efc126847b07a608c4030803906a657e4298843d2b32092208ad20500260436010805d04a503c6ae3801280e309fc2d0828c8027000401280010026497c11b4013800200841688067057e00e40088065077606c4009817500e2072caca827701e2017a038c1b901f24a745a3812906964a22009c00107be004403280e700e2205c8288013002d01c6000802100ce0afc32990cf055a01c402b40b588f60afc32988dd2bde47cc3ee881b001a02d408c40f1a66200aa077cba9271e032a014c0010052009c151805d04a900a60008027005203bc0eb815281df000401081df05460954078826f0052043409a847b004e0f4429b828b01dd04360009459004d00a6078826f0042077c151825501f600a408a81530ca604842d6810c8243000429b83d1004e2a946b78887081620cca29847b02690456000802705460954078826f0052135c24a81ed0a86045400e819d024211b40f241218002009c078826f03da0a8c010802904aa135c0ef80fb022a00742a1819d035e0e941ce83bb057e032a08ac001004e150c0f680fb092a0724b08811524560e941cf965b033202841dd8bfa822b00042a18027092a00840e49153020213dc23683410cb6401c10e81ed01f6077c08683010eea1ad41e085952cb6141c2848c530cca191a080c54303da125401085990752067400e846d245608743ba402981e209bc11180010042)))) (q (q (ReplayFast.packedGroup 6 0x1f600080830532009c02b808901ca06a40aa81030142023403e816505fe2be41988baa80fb009c00080570112028407281a9035a0eec041829902aa2ffc361819b28ba1d3403e81c309ae1684ad5408d850a0a3c16181648113000482f816501060a64147802705fe00b402b93af10161f04a848d8b033640ec1214083804e000402b917f01c60acc044816505fe020c046800100ae038ca2790a507b9020e07181030105023654b83bd03690226000829300ad01be1c486590566592494396f0804f01bc013800100ae02241348a7b030e0eec0d88293030602340bd83a12d4610dc0c583c9081e466a046c089004e000402b912304d10226037800100ae11b422d4087800201f6b14805680f70dac32c8389282a0bdc08d406f804e000402b96290385009e0008057004e01bc0cd9123038901be01385650002015c03781ff00f6042c0fb807d057a09f405b407d8002448c02b407b804e000402b9509039901be1c4836b0002015c03d80270002015c53d912303b101661c4836b00020b0402b40278002015c02c81c514f606a40d880270532513c0e0836100c606d202cc00100ae0dac1c4805900de01ee160826280df000402b8a7b021612b415c806303b501661c4836b0002015c2d081b100b201bc999816680df07fc32c846d06d60d041c485650002015c08581f705260cd41dd821b04560d845cc8b970aaa063202cc1ff0002009c02bc02100cd009e01383df000211b402b81c504b609bc32c836b071209b41dd834104ce151c2a2806f086e0e0c2ed83c901422da202bc56508da015c32c836b02160d04a37839904da083c153821729ee223481d405780821594000846d025e049c13681c104464a74058811704c203e42a385450d86176c339921d0261009e2d0800108da009c53896a30312088a013c0012d460712000c0130002016403d807d004e02ac33f82d1057e015c1318157051e0bfc5d4948d17a9015e1dd8bd9271e46645d48af7051e05540f4402788da004c013800100b229ec02080b106aa067c04385cd00fa0afc02b82b90986055c8b2828f026d015e15f846d0026000402c807b14f601041aa80b1033e01f433f82d1077603bc147962900ad021e361903d29a219fc16882bf17c62f5c35a8361054d01f600080132daa009c2f5903d0d8619d439d921d057e19fc1688437079201f41dd8c19182e0f8460a407d83b60afc1de8bd880cb098c78b84c280b3000403d801308ce01641aa821b0cfe0b4415f81e106c211bc2208bd680b3000403d80130cfe01640ef80e505a20afc53b4059800201ec013801302ce13f4b148182804f009c00995092c520242013c0010026119c33f82d11bee2cd436185eb2c52491c0bd822f01120672000c0130156004c01380590872000202cc013277e0acc0ab816d0ca6433c23d881b01924da40798487030d000600986c30026009c0718467000229c4229846f090e01640f081f280b30acc009848700ae11bc32990cf103603ccaca80132a1208a202bc20f2b2a052a000c02700260acc2098057000207a40a584fd2a1207c202bc467090e016433384528003004c01380e305660bb4013801301c60acc1e483bb0026542454b800105fe0a041758268804f015c120802704ae0532013c057219e414c40e82bf051e064416f86b5004d015e02b80a10566004c032950905890196b1480870295015e33f82d10026015c14286c307920b5a02bc2bf0cfe0b44159801314d24e3c3618a830146009e1dd81da802719fc0098025004e0234074806520be015c14782d1057e01f2046c0250026026c02b929d06ae06dc04684110395026e0098027005e0a3c15f90cf102a205c82988070fda20749d782fb05fe0234020817103760b7cb0e812906fa0dc491981ca810b02149d74097803e05cc8b6409183e205ec028819c810f0bac0a9407ba2fe004a037d20f120a19ca036c1572b16052a01bc2bf0329006600c8028805755fc0924019806e00ac03681ff0026035400c81b9031e01bc002805d077e00840958277013101be27080f080db00ac18c8012805700dc015801303fe54e4029d521000900ae0ff802b000a10cc9528294806f00a4091802900260354014824b00560c34043402b802607fc1ef805d08da003a00cc0132cfe50dc2868004801f003c073808d002600a400c804d00ad006600980e920be0092007c007001a001401b84fd000a003400380370056003c00280292626475c00c812b03221ad4b034019a63203d40378278801f00140068007006e00ac02e80050cfe00a48eb840b0566010c0aa84d7035e0eec00782850ca60afc08283f2801f17ac0d7824504ca006412382fb1b32043c32387d70c321fec98c800e806f00ac014803107a20824029822d263204ec23d840f00aa017408082bf09ce5594913885710b613542688813109622ec8678037042a1ad410f405387a214c40af821e805719fc1e883bf2a7251cc98788a1033e00ac04d83c5045900ae07884cf01aa54e401c867f00c213f407a816f05fe20543eb843d2c2a043a007ccc104f1001e002800701da0232003c005000e014c007801300564c4c0144053827e4c4c033802900ba018407880392a720354a39811d01320244101932d07760bfc2058097152d001e002805300ce001c1df8028800f019c036849109ae) (q (ReplayFast.packedGroup 6 0x1242d98e450eca49cc44a882929ed012600c82a308ce4fb2020c2a303fe110a01dc001054500de00c821b006e540c0134037886e006201ac48b22e500b671281851c35005e71682550d86095400b8192805700b407d8e1303be122c01594748067119c24581ed222210d4068402d886e03ea015c0fb01b2077a013c48b01b24fca007c4bb0016119c34e400b8016122425d86d7064e0c9418e86e506520bcc21b8027001e119c1609333218a408c090807305360d7c096967b008202741e0826f09ca0604571402781b24e8c005c00b097602a40968325064e0b5409382ab0dbe1dec25d87650d6a0304610400b864a1b7c3bd84bb063a16e401382ab024e048409683c10796002a013c4bb002f122c059400f855612ec192831d06520bd4242843720262db430792f9002a04d41c085b909fe142c09081fd025a0d9491283c101fa09bc1ea82108013003c004848b00010026007848b0012036a007c00f0006005c03840238be2012c91f401780060094001844d092e0c0c06b906503ae09ec20881aa80232b24428884f10161d84119400781ae4194003400f801212542438016801300242cf800f04d6017c22680d720ca001c146400f8b3e122c006c00102e9002624a84870926004c03340038002001c2b380030042002426182d303c209dc23f82b1263209ca004c001000e159c001802100320eec0048195006e00ec0c7929d20be0acc0cf83c9019602fc2f5811f00460582004c01900ea0eec00080070ace000c0d183610012003c9c7908b00220a3c099800c80230004001802101320b2caca881b01ea4c6409e400f86c20eec00782592bad003e00481a3003201d41dd800300420004236844121b241ac1d284951ada032c15f809904060a3c0e38b84801b2eb48458bae801300040038567000611b4159802106c20eec004826d0406125422083c917e500261b081a30776194c15f959300fe1ac422740078002001c1458003037a4a72003c0030042496c0038009001a001416984c301c20e541e880352c9a0bfcb4588150fae201c0ae8077099e03c407d400d8012000c010800d013210440c7400d8012000c010803305fe0044014828f275e200c80d9053219e328c0ca4009800e000c010820d044e073c0b480210a260002003c00303fe496c00640038042496c00081d7000a001c001874d00120b4c1398531001e083426b81b3044a1582007c00103ae002400382730a62496c00283d1004206e494e802c8013001c001874d24b600040eb800507a2008423680190062003c0d8804114e206e406280f9253a0d2405e81310a5e133c3838561111e222c3d7884d07ce102c207802b24ea05bcb258401027d001e010925b0002075c2368495023a04042a18393005213dc1a080070c9a009a001c0210002075c92d800507a2000c0dc929d08da29c406283490a5e00b40d885450a8e03540148041017a09841dd8009054a0264101828f0b42012417385db24a90026010800103ae496c00283d1000606e494e846d14e203141a4852f005a0eec0d880d5005203e4020805701ea0afc32985a108fe5b348f980490f721fdc424800905be084c03c934480af008400081d724b600141e8800303724a742368a71018a0d24297802d01aa00ec0144049903e208441483630ab60204109402d85a6038409c8272804708fc12b40038002075c92d846d0006008c2dd826b0792051a013c0050062003c10682b109ae11ec02a840f244e0c5427381010985008e00781d4800f001c1694001804e008c1b5846d0cb20d0402485450a8e0e24a0a800100ae0114b35802d243a0dbc339842b0bc20e340509364804f008c1b5846d0cb20d0402485450a8e01ec03283bb004e06b4011865908da01241a28059010601bc0f7814b03e201b40aa85a1212101be0328083004e00cc17f806f03260a3c042406f804e0bfc1dd802306d611b432c8341009215142a383450712505404184d7009a04d40c185db02fd0196011865908da01241a2805906d60d042a285470712505401381870242046c0ab81dd03b501260438083004e040c02481ff00de019494e928700fa07bc107814b02aa13a203ec1ff03ee040c0d682ff163e01f4a1d84fa80fb07fc8cc83bb169d01be01381030379019623680230cb20e24b78836b0cb2081a024c02306d611b432c83410712020c01381030002015c02483a705ba01bc18882c103be130c0c381570572034c17f89ba8093173400080572a12008c013810300b20ae403281d8805b000402b846d27c9008e000805701120594159804300fa009c0818d99005a0a1436185eb0c8640f432580230cb61084067402d8002015c04481652daa06a41dd82b3004e040c01680830532055403e808d009219d42fa825d212a2eba024c00100ae02240b296d503520eec1598027020600b403e8d9920be12bc0da83c900920a1c5fe408da656339c1a68aee811300040418299004e02240d48155049601f40818201290e523414783bb15e90226125802d00fa0004013810300ae03940db83fd160a0c2c189822303360c7c368836109ae4634551402d80fa0004013810300ae4a7401680e50402521ca53402d800206a4000808305324a740b2828f00fa0bec013802d010901f6013800101060a640168057011203940d4807d253a059414782ff0109) (ReplayFast.packedGroup 6 0x3d1421b840f1559002e01183bb08ce29c400581b107921d748bc8f128017008c2338a710042002c1dd800102aa009c012834f0039009e01183c9149900560118467007202b415a803d004e010401f8014804b01d40c04015804a0052020c2a1002900fe21d8014807300e400a4027804e005201ec03d002900ee0d980b4800300042204029805200fa012c025012900de017827a806b10dc01b4029884200a2017d2cd005e00140018032805f00ec01a803304a500761e4875d02c5005e01787f9003a1fea000c017000100fe04580008077300c0004037918e000201ac567000100ce02e8000805b1614000402b83ae0002014d4890001009e06e8000804b0184000402381b20002010c48b00010076402951880370004a8e842d003a07fc00d801508c603648fa802727da18c41e4851707762934556807914dd007600084630092000406c800117fe122c231842d096a5474b6285e90d6250cc02b801b0c6200547b28f8f1f1200747c8401b885e006a00ec28f00b5006e000803f00c2118c06e84c727da145c04940139ee2103c7bd400f83660442006c00103f2023a005c00100d2079c066400980020364b5640018002036c0058009001e29ec1e480010eba0a0c0ba804b077a1d4c1b981b903a207dc0e38ba680130034007960f00110036007800908c2004a005c00f0b66121c233913f08b6004a004c01b0012000414840098016002400682690316003c24486c124060b0400a9313030d0036006800104e1003600e800f2406000400a840f001a115c007400da65a0a0a005c00f0012002c9df800f083e119c30b84890e3e1b043078b6d018643141d182a90a121152004c00d0036000413882910026003c21c853108ce038ca278009033e0e1c44396cd02d5006e00d800c803b000414b401b8036007400584db09be003c24484cf000254748618023002a00841384023a406003a010c001001e122423182af0506451c8c483412d1a0742004c59b001212ca00dc00f17fe00040b580010036056a005c00b001d0076958800e8037014406d40138042006c0008013008a00545ff856902b61734017828f0475006e00e80210036004c0258001002629ec14180db07821d4c1b9401b80020084148801500620074009827109ae006c8fc829708ba0a0c06d81af02aa16b41e0817680370004424801b00460a0a00dc84f20a20d8c3b080010036074426b81af02aa013c97080eb001a444c0df820b0782036a011c0072d9a003200dc00100360a0c01481a68037135c0098001000e1174006829708fe0154207801b2af615b46b7401d8042008c0db801314f60072011c0010042004c0118271004a448c148402580020a0c01280298b5a036a012c021002600040118271050606e40e88025001a16cc1dd8467086e1a74a1986ef01b6432c0a3402587a20eec2d0847f2b621fe43ff87f726de43bc43392730d121a041714023804200041418015033e040c0de80230522009400685a12b16224440091a6804b135c0aa819f00020abc15b8013004a028404e9313052e013485a924902b60a7c04b4025ad5a004a011c02100020a0c00a8013085647d42678001009a2ffc0ad4021800205aa00bc1e503d60e9406840158076005406c8028802b008400a8e210052119c00b80231c59005e01484671c9a1d4c0128e45210e067c00b802b05d6018c72583611c0629c46f88c330599009601484670546421c0cf848b002e00ac019803706c21bcc41d94991c99005e00b82a30052119ca5c4017805216e422e8007002a000482f838f03ae387c711957d0059005600a802b0052005c21b8024802f008400a8035002e00ec015802908ce29c40198df11c8a4cb4205903f09fa392a01ad0590042092c15a40258076010401340158052008415184670042092c15a80af036e405400a953f002e29ec24580cd04324fb420583d8804300a400fd3f50001001e0fa8006803b0004138841103a1001e003800f80020092003c00701be553c2db800f03c6007c08380ba803700c42079226800f003c0f18495000e035cb7b91972a9d001e00785b503c6006c36296e9000d006e00785b5003a078c91885412dd2569c00d80c7000e005402e92db0409007688b80290042007414785b52462117c0f196e92b4e006c24a80c7000e005402e934b01ed008600781e30b6a164c91885412dd20b6c00d8495078e035c14596f72a9e01743ae8109047a0bf4023401d83c616d42c984f924621504b7495a7222e006c24a81ff0aca00d40108d6d003a035c82b40358d6a001c1444021970e2f2c5e9802117a2423c5df8059053a227c46a9329006901663c38035ac5a2f3a010c7810e66227414e401b864a006a00fc00f03c61254b7b8662803b09d4199401b818e01ac00780d70cc5003e00785b5003a00d400f876f03c6569c00e80c705b6006a00fc1e32b4e007406392312dd2150429f80210037006c00f401d821a007422880218b6e1b0465e401d83c6007406f85b711ae02a200ec39100ba0522007c00f004236ba00dc069002a007401081e30b6a569c24a817d00b236bc00d40598b6a1dc41b696e90a1e302200fc01f002a46eca7891cb013d015e3b9822f08c61b82025c001036206cc1418a7b04e1012621588c68083006436186c11c9a392c0208e3708f600dc00c81a50b5a))) (q (ReplayFast.packedGroup 2 0x5c6608288801300cc0ff80528003119c01a8009002a008c23380011f1214c40058a711db20034021801b1ee2135c01883d10046119c016936d1ef600ec7c7400d80363dc47b2828f002200a4009400b800200247c496ef2c06018c7c840018046005423380210002006c1dd800b001a0f2454f83611e76) (q (ReplayFast.packedGroup 1 0x4017803704fe001c015832d001e06ac1b083b50fde2104a4c8288800b000401981ff00320014022846b006e05540048295051e10c41f885cd035e) (ReplayFast.packedGroup 0 0xc0118001003e000e0018001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39276 : (runProg 6 (evenMask 217) (s39276,get4 s39276 0) p39276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h30 h38 h46 h52 h54 h70 h85 h94 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u30 (R u24 (R u21 Z1097 21) 24) 30)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s39276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R (R Z7852 u54 54) u128 128),(R u1 Z3 1)⟩,⟨Z778,Z4580,Z778,Z778⟩,⟨Z1812,(R Z5461 u22 22),Z1812,Z1812⟩,⟨Z2613,Z6774,Z2613,Z2613⟩⟩,⟨⟨Z165,Z3721,Z165,Z165⟩,⟨(R u91 Z982 91),(R Z4814 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),Z5872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2808,(R Z7079 u54 54),Z2808,Z2808⟩⟩,⟨⟨Z455,(R Z3996 u8 8),Z455,Z455⟩,⟨Z1331,Z4980,Z1331,Z1331⟩,⟨(R u108 Z2251 108),Z6198,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),(R Z7264 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z612,Z4292,Z612,Z612⟩,⟨(R u30 Z1516 30),Z5195,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2412,Z6550,Z2412,Z2412⟩,⟨Z3267,Z7463,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z813,Z4648,Z813,Z813⟩,⟨(R u116 Z1850 116),Z5583,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2677 116),(R Z6803 u54 54),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u70 Z287 70),Z3763,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u116 Z1031 116),(R Z4839 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5993,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2841,Z7137,Z2841,Z2841⟩⟩,⟨⟨Z496,(R Z4064 u22 22),Z496,Z496⟩,⟨(R u91 Z1380 91),Z5061,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z6238,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7304 u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z672,(R Z4360 u22 22),Z672,Z672⟩,⟨(R u91 Z1585 91),Z5256,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u46 Z2439 46),Z6594,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3283,Z7531,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3603,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4712,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1879 37),Z5689,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2694 116),Z6861,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z333,Z3830,Z333,Z333⟩,⟨(R u24 Z1154 24),(R Z4869 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u57 Z2070 57),(R Z6026 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 Z2891 116),Z7174,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4136,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),(R Z5095 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z6319,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),Z7362,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z725,Z4432,Z725,Z725⟩,⟨(R u24 Z1626 24),Z5349,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u57 Z2499 57),Z6681,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3357,(R Z7738 u54 54),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,(R Z4766 u8 8),Z930,Z930⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5749,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2740 101),Z7051,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z390 70),Z3868,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z4909,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u108 Z2158 108),(R Z6158 u54 54),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2942 121),Z7206,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z591 u44 44),Z4224,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5134,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6364,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z7403,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z758,Z4516,Z758,Z758⟩,⟨Z1726,(R Z5425 u22 22),Z1726,Z1726⟩,⟨Z2573,(R Z6747 u128 128),Z2573,Z2573⟩,⟨Z3433,(R Z7775 u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z796,Z4596,Z796,Z796⟩,⟨Z1817,Z5512,Z1817,Z1817⟩,⟨(R Z2619 u52 52),Z6779,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z177,Z3743,Z177,Z177⟩,⟨Z992,(R Z4819 u8 8),Z992,Z992⟩,⟨(R u101 Z1987 101),Z5962,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2821,Z7086,Z2821,Z2821⟩⟩,⟨⟨Z469,(R Z4012 u8 8),Z469,Z469⟩,⟨Z1353,Z4989,Z1353,Z1353⟩,⟨(R u108 Z2255 108),Z6204,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),(R Z7271 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4308,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 (R Z1524 u22 22) 30),(R Z5208 u22 22),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2420,(R Z6560 u54 54),Z2420,Z2420⟩,⟨Z3271,(R Z7480 u54 54),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3566,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z818,Z4664,Z818,Z818⟩,⟨(R u116 Z1854 116),Z5593,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2682 116),Z6840,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z3783,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u21 Z1060 21),(R Z4845 u8 8),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z2054,Z5998,Z2054,Z2054⟩,⟨Z2855,(R Z7144 u128 128),Z2855,Z2855⟩⟩,⟨⟨Z506,Z4080,Z506,Z506⟩,⟨(R u91 Z1385 91),Z5070,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),Z6264,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7311,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u46 Z678 46),Z4380,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1592 91),(R Z5313 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u46 Z2449 46),Z6610,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3319,(R Z7538 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),Z5695,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2698 116),(R Z6877 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z345,Z3839,Z345,Z345⟩,⟨Z1193,(R Z4884 u8 8),Z1193,Z1193⟩,⟨(R u121 Z2102 121),Z6110,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),Z7183,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4152,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z5106,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2325 u110 110),(R Z6337 u54 54),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3150 121),(R Z7369 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z729,Z4460,Z729,Z729⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5378,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u121 Z2532 121),(R (R Z6706 u54 54) u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3385,(R Z7745 u54 54),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,(R Z4785 u8 8),Z934,Z934⟩,⟨(R u101 Z1937 101),Z5769,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2790,Z7058,Z2790,Z2790⟩⟩,⟨⟨(R Z404 u88 88),Z3883,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1254,Z4918,Z1254,Z1254⟩,⟨Z2188,Z6162,Z2188,Z2188⟩,⟨Z2946,Z7213,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z598 108),Z4244,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5139,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2386,Z6370,Z2386,Z2386⟩,⟨Z3225,(R Z7410 u128 128),Z3225,Z3225⟩⟩,⟨⟨Z763,Z4532,Z763,Z763⟩,⟨(R Z1735 u38 38),(R Z5430 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2579 116),Z6754,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3443,(R Z7794 u54 54),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z802 u8 8),Z4612,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u116 Z2627 116),Z6788,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z188,Z3749,Z188,Z188⟩,⟨Z1003,(R Z4824 u8 8),Z1003,Z1003⟩,⟨(R u101 Z1997 101),Z5972,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2830,Z7093,Z2830,Z2830⟩⟩,⟨⟨Z478,(R Z4028 u8 8),Z478,Z478⟩,⟨Z1357,Z4997,Z1357,Z1357⟩,⟨(R u108 Z2259 108),(R Z6224 u54 54),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R Z7290 u54 54),Z2998,Z2998⟩⟩,⟨⟨Z647,(R Z4324 u22 22),Z647,Z647⟩,⟨(R u27 Z1559 27),Z5242,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6571,Z2430,Z2430⟩,⟨Z3275,(R (R Z7487 u54 54) u128 128),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z822,Z4680,Z822,Z822⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5599,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2686 116),(R Z6847 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3789,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4853 u8 8),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2058,Z6011,Z2058,Z2058⟩,⟨Z2859,(R Z7151 u128 128),Z2859,Z2859⟩⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,⟨(R u91 Z1390 91),Z5076,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6294,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3105,Z7318,Z3105,Z3105⟩⟩,⟨⟨(R u46 (R u30 Z687 30) 46),Z4400,(R u46 (R u30 Z687 30) 46),(R u46 (R u30 Z687 30) 46)⟩,⟨Z1603,(R Z5320 u22 22),Z1603,Z1603⟩,⟨(R Z2460 u44 44),(R Z6619 u54 54),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3327,(R Z7545 u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z904 u22 22),(R Z4747 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1891 101),Z5713,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),Z7037,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3858,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4892 u8 8),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u46 Z2122 46),Z6130,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2931 121),Z7192,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z567,Z4172,Z567,Z567⟩,⟨(R u91 Z1424 91),Z5119,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2341 46),Z6341,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u30 Z3171 30),(R Z7376 u128 128),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨Z739,Z4476,Z739,Z739⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5413,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2561,Z6733,Z2561,Z2561⟩,⟨Z3408,Z7761,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),(R Z4792 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),Z5848,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,(R Z7065 u54 54),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z417 1),Z3890,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4939,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2195 u44 44),Z6170,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2950 57),Z7252,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4260,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1501 30),Z5146,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2398,(R Z6392 u54 54),Z2398,Z2398⟩,⟨Z3257,(R Z7450 u54 54),Z3257,Z3257⟩⟩,⟨⟨Z768,Z4548,Z768,Z768⟩,⟨Z1761,(R Z5441 u22 22),Z1761,Z1761⟩,⟨(R u116 Z2583 116),(R Z6761 u54 54),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3449,Z7810,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,Z4628,Z807,Z807⟩,⟨(R u108 Z1846 108),Z5536,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2646,Z6796,Z2646,Z2646⟩⟩,⟨⟨Z192,Z3756,Z192,Z192⟩,⟨(R u116 Z1019 116),(R Z4834 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2011,Z5989,Z2011,Z2011⟩,⟨Z2834,Z7132,Z2834,Z2834⟩⟩,⟨⟨Z484,(R Z4044 u8 8),Z484,Z484⟩,⟨(R u27 Z1374 27),Z5045,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2264 108),(R Z6230 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7297,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4344 u22 22),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1570 27),Z5251,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,(R Z6590 u54 54),Z2434,Z2434⟩,⟨Z3279,Z7526,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3579,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z826,Z4696,Z826,Z826⟩,⟨(R u108 Z1862 108),Z5650,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2690 116),Z6854,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3823,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4861 u8 8),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2062,(R Z6020 u54 54),Z2062,Z2062⟩,⟨(R u24 Z2879 24),(R Z7170 u54 54),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u27 Z518 27),Z4120,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z5085,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),Z6315,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),Z7357,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u70 Z702 70),Z4420,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u30 (R u24 Z1617 24) 30),Z5340,(R u30 (R u24 Z1617 24) 30),(R u30 (R u24 Z1617 24) 30)⟩,⟨(R u108 Z2479 108),Z6624,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3351,(R (R Z7565 u54 54) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,(R Z4757 u8 8),Z920,Z920⟩,⟨(R u101 Z1896 101),Z5736,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),Z7044,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u70 Z383 70),Z3862,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u24 Z1208 24),(R Z4899 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2141 u44 44),Z6138,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2935 121),(R Z7199 u54 54),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z587 u44 44),Z4188,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1428 91),Z5127,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6346 u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7395 u54 54),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z753,Z4500,Z753,Z753⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5420 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2567 u52 52) u54 54),Z6740,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩,⟨Z3417,(R Z7768 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨(R u91 Z973 91),(R (R Z4802 u8 8) u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),Z5852,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2803,Z7072,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4953 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),Z6179,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2955 57),Z7257,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z608,Z4276,Z608,Z608⟩,⟨(R u30 Z1507 30),Z5181,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2406,(R Z6398 u128 128),Z2406,Z2406⟩,⟨(R Z3262 u128 128),Z7456,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z773,Z4564,Z773,Z773⟩,⟨Z1786,(R Z5454 u22 22),Z1786,Z1786⟩,⟨Z2587,Z6765,Z2587,Z2587⟩,⟨Z3470,(R Z7817 u128 128),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4584,Z783,Z783⟩,⟨Z1813,(R Z5462 u22 22),Z1813,Z1813⟩,⟨(R Z2615 u52 52),(R Z6776 u54 54),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3722,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z985,(R Z4815 u8 8),Z985,Z985⟩,⟨(R u37 Z1974 37),(R Z5943 u54 54),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,Z7080,Z2811,Z2811⟩⟩,⟨⟨Z459,(R Z4000 u8 8),Z459,Z459⟩,⟨Z1347,Z4983,Z1347,Z1347⟩,⟨(R u108 Z2252 108),Z6199,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),Z7267,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R u30 Z1519 30),Z5196,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2414,(R Z6557 u54 54),Z2414,Z2414⟩,⟨Z3268,(R Z7465 u54 54),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z814,Z4652,Z814,Z814⟩,⟨Z1851,Z5588,Z1851,Z1851⟩,⟨(R u116 Z2678 116),Z6804,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u70 Z288 70),Z3775,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u116 Z1035 116),(R Z4840 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5994,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2850,Z7140,Z2850,Z2850⟩⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,⟨(R u91 Z1381 91),Z5062,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),Z6254,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,Z7305,Z3052,Z3052⟩⟩,⟨⟨(R u30 Z674 30),(R Z4364 u22 22),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1586 91),Z5258,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,(R Z6598 u128 128),Z2443,Z2443⟩,⟨Z3284,Z7534,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3604,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4716,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1880 37),Z5690,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2695 116),(R Z6862 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨(R u24 Z1157 24),(R Z4874 u8 8),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u57 Z2074 57),Z6102,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u116 Z2897 116),Z7178,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u91 Z546 91),Z4140,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z5102,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z6320,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),Z7365,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z726,Z4436,Z726,Z726⟩,⟨(R (R Z1653 u88 88) u94 94),Z5352,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u121 Z2516 121),(R Z6701 u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3359,Z7739,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,(R Z4770 u8 8),Z931,Z931⟩,⟨(R u101 Z1932 101),Z5750,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2748 u85 85),(R Z7052 u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u70 Z392 70),Z3875,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z4910,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u108 Z2159 108),(R Z6159 u54 54),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2943 121),Z7207,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z593,Z4228,Z593,Z593⟩,⟨(R u30 Z1457 30),Z5135,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6366,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3211,Z7406,Z3211,Z3211⟩⟩,⟨⟨Z759,Z4520,Z759,Z759⟩,⟨Z1732,(R Z5427 u22 22),Z1732,Z1732⟩,⟨Z2574,Z6748,Z2574,Z2574⟩,⟨Z3437,(R Z7788 u54 54),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z798 u8 8),Z4600,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨(R u116 Z2621 116),Z6783,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z180,Z3745,Z180,Z180⟩,⟨(R u24 Z995 24),(R Z4821 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1988 101),Z5963,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2824,Z7087,Z2824,Z2824⟩⟩,⟨⟨Z471,(R Z4016 u8 8),Z471,Z471⟩,⟨(R Z1354 u94 94),Z4994,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2256 108),Z6214,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),(R Z7284 u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4312,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5211 u22 22),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2424,Z6561,Z2424,Z2424⟩,⟨Z3272,Z7481,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨Z819,Z4668,Z819,Z819⟩,⟨(R u108 Z1855 108),Z5595,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2683 116),Z6843,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z3784,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4847 u8 8),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2055,Z6000,Z2055,Z2055⟩,⟨Z2856,Z7147,Z2856,Z2856⟩⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,⟨(R u91 Z1387 91),Z5071,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R Z6282 u54 54),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7312,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u46 (R u30 Z681 30) 46),Z4384,(R u46 (R u30 Z681 30) 46),(R u46 (R u30 Z681 30) 46)⟩,⟨(R u91 Z1596 91),(R Z5314 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u46 Z2450 46),Z6611,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3321,Z7541,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4732,Z883,Z883⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5699,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 Z2699 116),(R Z6881 u54 54),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3840,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1194,(R Z4885 u8 8),Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z6113,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2917 57),(R Z7185 u54 54),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4156,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z5110,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2330 46),(R Z6338 u54 54),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3155,Z7372,Z3155,Z3155⟩⟩,⟨⟨Z732,Z4464,Z732,Z732⟩,⟨(R (R Z1657 u88 88) u128 128),Z5399,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2537,(R Z6710 u128 128),Z2537,Z2537⟩,⟨Z3386,Z7746,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,(R Z4786 u8 8),Z935,Z935⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5770,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2792,Z7059,Z2792,Z2792⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4919,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2191 u44 44),Z6163,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7214 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4248,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5141,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2388,(R Z6389 u54 54),Z2388,Z2388⟩,⟨Z3234,Z7444,Z3234,Z3234⟩⟩,⟨⟨Z764,Z4536,Z764,Z764⟩,⟨(R Z1737 u38 38),(R Z5431 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2580 116),Z6755,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3445,(R (R Z7795 u54 54) u128 128),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z803 u8 8),Z4616,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1831,Z5529,Z1831,Z1831⟩,⟨(R u116 Z2630 116),(R Z6790 u54 54),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z189,Z3750,Z189,Z189⟩,⟨(R u24 Z1006 24),(R Z4825 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1998 101),Z5973,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2831,(R Z7094 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z480,(R Z4032 u8 8),Z480,Z480⟩,⟨(R Z1358 u94 94),Z4999,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2260 108),Z6225,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7291 u54 54) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z648,(R Z4328 u22 22),Z648,Z648⟩,⟨(R u27 Z1560 27),Z5244,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,Z6572,Z2431,Z2431⟩,⟨Z3276,(R Z7488 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z823,Z4684,Z823,Z823⟩,⟨(R u108 Z1859 108),Z5606,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2687 116),Z6848,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z300,Z3791,Z300,Z300⟩,⟨(R u70 Z1140 70),(R Z4855 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2059,(R Z6017 u54 54),Z2059,Z2059⟩,⟨Z2867,(R Z7164 u54 54),Z2867,Z2867⟩⟩,⟨⟨Z511,Z4108,Z511,Z511⟩,⟨(R u91 Z1393 91),Z5077,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6310,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u57 Z3106 57),(R Z7319 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u46 (R u30 Z690 30) 46),Z4408,(R u46 (R u30 Z690 30) 46),(R u46 (R u30 Z690 30) 46)⟩,⟨Z1606,Z5327,Z1606,Z1606⟩,⟨(R u108 Z2466 108),(R Z6620 u54 54),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3337,(R Z7558 u54 54),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z906 u22 22),(R Z4749 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1892 101),Z5721,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7038,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3859,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4894 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u46 Z2124 46),Z6134,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2932 121),Z7193,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z570,Z4176,Z570,Z570⟩,⟨(R u91 Z1425 91),Z5121,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2342 46),Z6342,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u46 (R u30 Z3174 30) 46),(R Z7389 u54 54),(R u46 (R u30 Z3174 30) 46),(R u46 (R u30 Z3174 30) 46)⟩⟩,⟨⟨Z744,Z4480,Z744,Z744⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5414,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2562 u52 52) u54 54),Z6734,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,⟨Z3412,(R Z7762 u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3694,Z139,Z139⟩,⟨(R u27 Z954 27),(R Z4795 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z5849,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2800,Z7066,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z424 1),Z3891,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4940,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),Z6174,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2951 57),(R Z7254 u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,Z4264,Z605,Z605⟩,⟨(R u30 Z1503 30),Z5153,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2401,Z6393,Z2401,Z2401⟩,⟨(R Z3258 u128 128),Z7451,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨Z1763,(R Z5443 u22 22),Z1763,Z1763⟩,⟨Z2584,Z6762,Z2584,Z2584⟩,⟨Z3463,(R Z7811 u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,Z4636,Z808,Z808⟩,⟨(R u116 Z1847 116),Z5538,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2674 116),Z6797,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z193,Z3757,Z193,Z193⟩,⟨(R u116 Z1025 116),(R Z4836 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2032 u38 38),Z5990,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2837,(R Z7134 u54 54),Z2837,Z2837⟩⟩,⟨⟨Z485,(R Z4048 u8 8),Z485,Z485⟩,⟨(R u27 Z1377 27),Z5057,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),Z6233,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7298,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4348 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1572 27),Z5252,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,(R Z6591 u54 54),Z2435,Z2435⟩,⟨Z3280,(R Z7528 u54 54),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z828,Z4700,Z828,Z828⟩,⟨(R u116 Z1863 116),Z5659,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2691 116),(R Z6855 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3824,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4864 u8 8),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2063,Z6021,Z2063,Z2063⟩,⟨(R (R Z2880 u52 52) u54 54),(R (R Z7171 u54 54) u128 128),(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩⟩,⟨⟨(R u27 Z522 27),Z4124,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R Z5089 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z6316,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R Z7359 u54 54),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u70 Z708 70),Z4423,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u30 (R u24 Z1620 24) 30),Z5341,(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z6626 u128 128),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3352,(R Z7566 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z922,(R Z4758 u8 8),Z922,Z922⟩,⟨(R u101 Z1898 101),Z5737,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),Z7045,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z384,Z3863,Z384,Z384⟩,⟨(R u24 Z1210 24),(R Z4901 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2145 108),Z6139,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),Z7200,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4192,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1429 91),Z5131,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6347 u128 128),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R Z7396 u54 54) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z754,Z4504,Z754,Z754⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5421 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2568 116),Z6743,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3418,Z7771,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3716,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),(R (R Z4806 u8 8) u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z5869,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,Z7073,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z441 65),(R Z3988 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R Z4955 u22 22),Z1307,Z1307⟩,⟨(R u108 Z2205 108),Z6180,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2956 57),Z7260,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4280,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u30 Z1510 30),Z5184,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2407,Z6534,Z2407,Z2407⟩,⟨Z3263,(R Z7458 u54 54),Z3263,Z3263⟩⟩,⟨⟨Z774,Z4568,Z774,Z774⟩,⟨Z1787,(R Z5455 u22 22),Z1787,Z1787⟩,⟨Z2592,Z6769,Z2592,Z2592⟩,⟨Z3471,(R Z7846 u54 54),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z784,Z4588,Z784,Z784⟩,⟨Z1814,(R Z5469 u22 22),Z1814,Z1814⟩,⟨(R Z2616 u52 52),Z6777,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3724,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z989,(R Z4816 u8 8),Z989,Z989⟩,⟨(R u101 Z1985 101),Z5958,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2813,(R Z7081 u128 128),Z2813,Z2813⟩⟩,⟨⟨Z462,(R Z4004 u8 8),Z462,Z462⟩,⟨Z1348,Z4985,Z1348,Z1348⟩,⟨(R u108 Z2253 108),Z6201,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),(R Z7269 u54 54),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z621,Z4300,Z621,Z621⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5197,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2415,(R Z6558 u54 54),Z2415,Z2415⟩,⟨Z3269,Z7466,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z815,Z4656,Z815,Z815⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5591,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2679 116),(R Z6805 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u70 Z289 70),Z3776,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1036 u88 88),(R Z4842 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2047,Z5995,Z2047,Z2047⟩,⟨Z2853,(R Z7142 u54 54),Z2853,Z2853⟩⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,⟨(R u91 Z1383 91),Z5067,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),Z6258,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7306 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4368 u22 22),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1590 91),Z5261,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,(R Z6600 u128 128),Z2444,Z2444⟩,⟨Z3288,(R Z7536 u54 54),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u65 Z859 65),Z4720,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1882 37),Z5691,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u116 Z2696 116),(R Z6875 u54 54),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,⟨(R u24 Z1158 24),(R Z4876 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2086,Z6104,Z2086,Z2086⟩,⟨(R (R Z2909 u88 88) u128 128),Z7179,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),Z5103,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z6330,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),(R Z7367 u54 54),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z727,Z4448,Z727,Z727⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5358,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u121 Z2523 121),(R Z6702 u54 54),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3382,(R Z7740 u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,(R Z4773 u8 8),Z932,Z932⟩,⟨(R u101 Z1934 101),Z5751,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2780,Z7053,Z2780,Z2780⟩⟩,⟨⟨(R u70 Z394 70),Z3880,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4915,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2168 u110 110),(R Z6160 u54 54),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2944 121),Z7210,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4232,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1461 21),Z5136,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨Z3219,(R Z7408 u54 54),Z3219,Z3219⟩⟩,⟨⟨Z760,Z4524,Z760,Z760⟩,⟨(R Z1733 u38 38),(R Z5428 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2577,Z6749,Z2577,Z2577⟩,⟨Z3439,Z7789,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),Z4604,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨(R u116 Z2623 116),Z6784,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z184,Z3746,Z184,Z184⟩,⟨(R u24 Z1000 24),(R Z4822 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1995 101),Z5966,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2827,Z7090,Z2827,Z2827⟩⟩,⟨⟨Z472,(R Z4020 u8 8),Z472,Z472⟩,⟨(R Z1355 u94 94),Z4995,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2257 108),Z6216,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z7285,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4316 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨Z2427,Z6562,Z2427,Z2427⟩,⟨Z3273,(R Z7482 u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z820,Z4672,Z820,Z820⟩,⟨(R u116 Z1856 116),Z5596,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2684 116),(R Z6845 u54 54),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z3786,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4849 u8 8),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2056,Z6009,Z2056,Z2056⟩,⟨Z2857,(R Z7149 u54 54),Z2857,Z2857⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨(R u91 Z1388 91),Z5074,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R Z6284 u54 54),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7315,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u30 Z683 30),Z4388,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1597 91),(R Z5315 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 Z2451 46),(R Z6617 u54 54),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3323,(R Z7543 u54 54),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z887,(R Z4740 u8 8),Z887,Z887⟩,⟨(R u101 Z1889 101),Z5700,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,(R (R Z6882 u54 54) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R Z348 u69 69),Z3841,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4887 u8 8),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2112,Z6114,Z2112,Z2112⟩,⟨(R u57 Z2926 57),Z7186,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z560,Z4164,Z560,Z560⟩,⟨(R u91 Z1422 91),Z5115,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2332 46),(R Z6339 u54 54),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3158,(R Z7374 u54 54),Z3158,Z3158⟩⟩,⟨⟨Z733,Z4468,Z733,Z733⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z5402,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2541,Z6731,Z2541,Z2541⟩,⟨Z3388,(R Z7747 u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R Z4787 u8 8),Z936,Z936⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5839,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2794,Z7060,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),Z3887,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4925,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6164,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2948 57),Z7248,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z602,Z4252,Z602,Z602⟩,⟨(R Z1496 u94 94),Z5142,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2389,(R Z6390 u54 54),Z2389,Z2389⟩,⟨Z3237,Z7445,Z3237,Z3237⟩⟩,⟨⟨Z765,Z4540,Z765,Z765⟩,⟨Z1759,(R Z5432 u22 22),Z1759,Z1759⟩,⟨(R u116 Z2581 116),Z6756,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3446,(R Z7796 u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z4620,Z805,Z805⟩,⟨(R (R Z1842 u44 44) u52 52),Z5532,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2632,Z6791,Z2632,Z2632⟩⟩,⟨⟨Z190,Z3752,Z190,Z190⟩,⟨(R Z1013 u52 52),(R Z4826 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1999 101),Z5974,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2832,Z7128,Z2832,Z2832⟩⟩,⟨⟨Z481,(R Z4036 u8 8),Z481,Z481⟩,⟨(R u27 Z1365 27),Z5000,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2261 108),Z6227,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7292 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4332 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1565 27),Z5245,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z6583,Z2432,Z2432⟩,⟨Z3277,Z7522,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3577,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z824,Z4688,Z824,Z824⟩,⟨(R u116 Z1860 116),Z5634,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2688 116),Z6851,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3792,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R Z4857 u8 8),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2060,(R Z6018 u54 54),Z2060,Z2060⟩,⟨(R u24 Z2868 24),Z7165,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,⟨Z1394,Z5078,Z1394,Z1394⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6313,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3110 57),Z7353,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z698,Z4412,Z698,Z698⟩,⟨(R u30 (R u24 Z1608 24) 30),Z5328,(R u30 (R u24 Z1608 24) 30),(R u30 (R u24 Z1608 24) 30)⟩,⟨(R u108 Z2468 108),Z6621,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3339,Z7559,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z908 u22 22),(R Z4755 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1894 101),Z5734,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7039,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u70 Z380 70),Z3860,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1199 u88 88),(R Z4896 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u46 Z2134 46),Z6136,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2933 121),Z7194,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z576,Z4180,Z576,Z576⟩,⟨(R u91 Z1426 91),Z5122,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2345 46),Z6344,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u46 (R u30 Z3177 30) 46),Z7390,(R u46 (R u30 Z3177 30) 46),(R u46 (R u30 Z3177 30) 46)⟩⟩,⟨⟨Z747,Z4488,Z747,Z747⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5418 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2563 u52 52) u54 54),Z6738,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,⟨Z3413,(R Z7766 u54 54),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R u91 Z967 91),(R Z4798 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1961 37),Z5850,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2801,(R Z7067 u128 128),Z2801,Z2801⟩⟩,⟨⟨Z429,(R Z3976 u8 8),Z429,Z429⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4941,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2198 108),Z6177,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2952 57),Z7255,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4268,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u30 Z1504 30),Z5163,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2403,Z6394,Z2403,Z2403⟩,⟨(R Z3259 u128 128),(R Z7452 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z771,Z4556,Z771,Z771⟩,⟨Z1765,(R Z5447 u22 22),Z1765,Z1765⟩,⟨Z2585,(R Z6763 u128 128),Z2585,Z2585⟩,⟨Z3465,(R Z7815 u54 54),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4640,Z811,Z811⟩,⟨Z1848,Z5553,Z1848,Z1848⟩,⟨(R u116 Z2675 116),Z6798,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u70 Z284 70),Z3758,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1029,(R Z4837 u8 8),Z1029,Z1029⟩,⟨(R (R Z2033 u8 8) u38 38),Z5991,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2839,Z7135,Z2839,Z2839⟩⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,⟨(R u91 Z1378 91),Z5059,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),Z6234,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7299,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4352 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1580 91),Z5253,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u46 Z2437 46),(R Z6592 u54 54),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3281,Z7529,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z829,Z4704,Z829,Z829⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5669,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2692 116),Z6858,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4865 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2064,Z6022,Z2064,Z2064⟩,⟨(R u116 Z2886 116),(R Z7172 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z528 27),Z4128,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1398 27),(R Z5090 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),Z6317,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3137 121),Z7360,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4424,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u30 (R u24 Z1621 24) 30),Z5347,(R u30 (R u24 Z1621 24) 30),(R u30 (R u24 Z1621 24) 30)⟩,⟨(R u57 Z2490 57),(R Z6678 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z924,(R Z4759 u8 8),Z924,Z924⟩,⟨(R u101 Z1899 101),Z5747,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z7048,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,⟨(R u24 Z1219 24),Z4905,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2147 108),Z6150,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),(R Z7201 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4212,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,Z5132,Z1447,Z1447⟩,⟨(R u46 Z2352 46),(R Z6348 u128 128),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7401,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5422 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2570 116),(R Z6745 u54 54),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3420,(R Z7773 u54 54),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z979 91),(R (R Z4811 u8 8) u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),Z5870,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2805,Z7074,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3992 u8 8) u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1318 30),Z4967,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2222,Z6194,Z2222,Z2222⟩,⟨(R u121 Z2973 121),(R Z7262 u54 54),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4284,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1512 30),Z5185,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2409,Z6538,Z2409,Z2409⟩,⟨Z3265,Z7459,Z3265,Z3265⟩⟩,⟨⟨Z775,Z4572,Z775,Z775⟩,⟨Z1788,(R Z5457 u22 22),Z1788,Z1788⟩,⟨Z2594,Z6770,Z2594,Z2594⟩,⟨Z3472,(R (R Z7847 u54 54) u128 128),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z4592,Z790,Z790⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R Z2618 u52 52),(R Z6778 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z174,Z3742,Z174,Z174⟩,⟨(R u24 Z990 24),(R Z4818 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1986 101),Z5961,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2815,Z7085,Z2815,Z2815⟩⟩,⟨⟨Z463,(R Z4008 u8 8),Z463,Z463⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨(R u108 Z2254 108),Z6202,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z7270,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4304,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5204,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨Z2418,(R Z6559 u54 54),Z2418,Z2418⟩,⟨Z3270,(R Z7467 u128 128),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z817,Z4660,Z817,Z817⟩,⟨(R u108 Z1853 108),Z5592,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2680 116),Z6839,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u70 Z293 70),Z3780,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u21 Z1057 21),(R Z4843 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2053,Z5996,Z2053,Z2053⟩,⟨Z2854,Z7143,Z2854,Z2854⟩⟩,⟨⟨Z504,Z4076,Z504,Z504⟩,⟨(R u91 Z1384 91),Z5068,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),Z6262,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3074 u52 52),Z7310,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u30 Z677 30),Z4372,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1591 91),Z5266,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,Z6609,Z2445,Z2445⟩,⟨Z3317,Z7537,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1883 37),Z5693,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2697 116),Z6876,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z343,Z3837,Z343,Z343⟩,⟨(R u21 Z1164 21),(R Z4879 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z6106,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2914 57),Z7180,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z5104,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z6332,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),Z7368,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z728,Z4456,Z728,Z728⟩,⟨(R (R Z1655 u94 94) u128 128),Z5360,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2529 121),(R Z6704 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3384,Z7743,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,(R Z4777 u8 8),Z933,Z933⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5752,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨Z2783,Z7054,Z2783,Z2783⟩⟩,⟨⟨Z397,Z3881,Z397,Z397⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z4916,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨Z2170,Z6161,Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R Z7212 u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z596,Z4240,Z596,Z596⟩,⟨(R u21 Z1467 21),Z5138,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2385,Z6369,Z2385,Z2385⟩,⟨Z3221,Z7409,Z3221,Z3221⟩⟩,⟨⟨Z761,Z4528,Z761,Z761⟩,⟨(R Z1734 u38 38),(R Z5429 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2578 116),Z6750,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3441,(R Z7790 u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z801 u8 8),Z4608,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1822,Z5521,Z1822,Z1822⟩,⟨(R u116 Z2626 116),Z6785,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z186,Z3747,Z186,Z186⟩,⟨(R u24 Z1001 24),(R Z4823 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1996 101),Z5970,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2829,(R Z7092 u54 54),Z2829,Z2829⟩⟩,⟨⟨Z475,(R Z4024 u8 8),Z475,Z475⟩,⟨(R Z1356 u94 94),Z4996,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2258 108),(R Z6222 u54 54),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R Z7286 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,(R Z4320 u22 22),Z645,Z645⟩,⟨(R u27 Z1554 27),Z5241,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z6570,Z2429,Z2429⟩,⟨Z3274,(R Z7486 u54 54),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z821,Z4676,Z821,Z821⟩,⟨Z1857,Z5598,Z1857,Z1857⟩,⟨(R u116 Z2685 116),Z6846,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3787,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4852 u8 8),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2057,Z6010,Z2057,Z2057⟩,⟨Z2858,Z7150,Z2858,Z2858⟩⟩,⟨⟨Z509,Z4096,Z509,Z509⟩,⟨(R u91 Z1389 91),Z5075,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z6285,Z2276,Z2276⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7317 u54 54),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u46 Z684 46),Z4396,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1598 91),(R Z5316 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2455,(R Z6618 u54 54),Z2455,Z2455⟩,⟨Z3326,Z7544,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z898,(R Z4741 u8 8),Z898,Z898⟩,⟨(R u101 Z1890 101),Z5705,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2712 37),(R Z6883 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z349 u69 69),Z3854,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4888 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2117,Z6115,Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R Z7187 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨(R u91 Z1423 91),Z5116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2335 46),(R Z6340 u54 54),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u46 (R u30 Z3168 30) 46),Z7375,(R u46 (R u30 Z3168 30) 46),(R u46 (R u30 Z3168 30) 46)⟩⟩,⟨⟨Z738,Z4472,Z738,Z738⟩,⟨Z1659,Z5412,Z1659,Z1659⟩,⟨Z2551,Z6732,Z2551,Z2551⟩,⟨Z3390,(R Z7760 u54 54),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),(R Z4788 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1958,Z5847,Z1958,Z1958⟩,⟨Z2795,Z7063,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z415 1),Z3888,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4937 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6166 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2949 57),Z7249,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z603,(R Z4256 u22 22),Z603,Z603⟩,⟨(R (R Z1498 u85 85) u94 94),Z5144,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2392,(R Z6391 u54 54),Z2392,Z2392⟩,⟨Z3251,Z7448,Z3251,Z3251⟩⟩,⟨⟨Z766,Z4544,Z766,Z766⟩,⟨Z1760,(R Z5439 u22 22),Z1760,Z1760⟩,⟨(R u116 Z2582 116),Z6759,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3447,(R Z7809 u54 54),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z4624,Z806,Z806⟩,⟨Z1845,Z5533,Z1845,Z1845⟩,⟨Z2639,(R Z6792 u128 128),Z2639,Z2639⟩⟩,⟨⟨Z191,Z3754,Z191,Z191⟩,⟨Z1018,(R Z4827 u8 8),Z1018,Z1018⟩,⟨(R u101 Z2000 101),Z5975,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2833,Z7129,Z2833,Z2833⟩⟩,⟨⟨Z482,(R Z4040 u8 8),Z482,Z482⟩,⟨(R u27 Z1372 27),Z5003,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2262 108),Z6228,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7293,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4336 u22 22),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1566 27),Z5247,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,(R Z6589 u54 54),Z2433,Z2433⟩,⟨Z3278,Z7523,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z825,Z4692,Z825,Z825⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5644,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2689 116),(R Z6853 u54 54),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3820,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1148,(R Z4860 u8 8),Z1148,Z1148⟩,⟨Z2061,(R Z6019 u54 54),Z2061,Z2061⟩,⟨(R u24 Z2869 24),(R Z7166 u128 128),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u27 Z515 27),Z4116,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1395 27),Z5083,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6314,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3117 57),Z7354,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u70 Z699 70),Z4416,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u24 Z1614 24),Z5329,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2470,Z6622,Z2470,Z2470⟩,⟨Z3341,(R Z7564 u54 54),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z914,(R Z4756 u8 8),Z914,Z914⟩,⟨(R u101 Z1895 101),Z5735,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7043,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u70 Z381 70),Z3861,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u24 Z1206 24),(R Z4898 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u46 Z2135 46),Z6137,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2934 121),Z7197,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z582,Z4184,Z582,Z582⟩,⟨(R u91 Z1427 91),Z5124,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2348 46),(R Z6345 u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7391 u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z752,Z4492,Z752,Z752⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5419 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2564 u52 52) u54 54),Z6739,(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩,⟨Z3415,(R (R Z7767 u54 54) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z149,Z3701,Z149,Z149⟩,⟨(R u91 Z971 91),(R (R Z4799 u8 8) u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),Z5851,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2802,Z7068,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),(R Z3980 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4952 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2201 108),Z6178,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2954 57),(R Z7256 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4272,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1506 30),Z5180,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2404,Z6395,Z2404,Z2404⟩,⟨(R Z3260 u128 128),Z7453,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z772,Z4560,Z772,Z772⟩,⟨Z1773,(R Z5452 u22 22),Z1773,Z1773⟩,⟨Z2586,Z6764,Z2586,Z2586⟩,⟨Z3469,(R (R Z7816 u54 54) u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z4644,Z812,Z812⟩,⟨(R u108 Z1849 108),Z5575,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2676 116),Z6801,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u70 Z285 70),Z3760,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u116 Z1030 116),(R Z4838 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5992,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2840,(R Z7136 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,⟨(R u91 Z1379 91),Z5060,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z6236,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7302,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,(R Z4356 u22 22),Z671,Z671⟩,⟨(R u91 Z1584 91),Z5255,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u46 Z2438 46),Z6593,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3282,(R Z7530 u128 128),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z830,Z4708,Z830,Z830⟩,⟨(R u37 Z1878 37),Z5688,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2693 116),(R Z6860 u54 54),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z332,Z3828,Z332,Z332⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4866 u8 8),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u57 Z2067 57),Z6023,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2888,Z7173,Z2888,Z2888⟩⟩,⟨⟨(R u27 Z531 27),Z4135,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R Z5091 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z6318,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),(R Z7361 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨(R u30 Z1622 30),Z5348,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u57 Z2493 57),(R Z6680 u54 54),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3355,Z7736,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,(R Z4761 u8 8),Z927,Z927⟩,⟨(R u101 Z1901 101),Z5748,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),(R Z7050 u54 54),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z388,Z3866,Z388,Z388⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4908,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2157 108),(R Z6157 u54 54),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),Z7205,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4220,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u30 Z1450 30),Z5133,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6362,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7402,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z757,Z4512,Z757,Z757⟩,⟨Z1712,(R Z5424 u22 22),Z1712,Z1712⟩,⟨(R u116 Z2571 116),Z6746,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3432,Z7774,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),(R Z4813 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),Z5871,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z7077,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),(R Z3995 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1324 30),Z4979,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2250 108),Z6197,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z7263,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4288,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 Z1513 30),Z5190,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2411,Z6540,Z2411,Z2411⟩,⟨Z3266,(R Z7460 u128 128),Z3266,Z3266⟩⟩,⟨⟨Z777,Z4576,Z777,Z777⟩,⟨Z1791,(R Z5460 u22 22),Z1791,Z1791⟩,⟨Z2606,Z6771,Z2606,Z2606⟩,⟨Z3473,(R Z7848 u128 128),Z3473,Z3473⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39276 ok39276)
