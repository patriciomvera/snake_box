import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s32064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 9297915703657241051164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 8117450188125295378468) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098481635332) (lf 3359091) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686285) (lf 6862999537914772619308) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 76974940848136) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567834670) (lf 8191345269503022563398) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704687641) (lf 1026927928967725100) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827497320592) (lf 1112473779482869768) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950549) (lf 6051225687487578062860) (lf 16711950549) (lf 16711950549)) (lf 2089207)) (node (node (lf 121508719730843) (lf 837768496401563700) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 1112511163281424398) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 8781496933888400261134) (lf 123710025195735) (lf 123710025195735)) (lf 3195149))) (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 7822284264148849655836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115490054320) (lf 1112510067527876678) (lf 106115490054320) (lf 106115490054320)) (node (lf 136355549839528) (lf 122056797306916) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 122891) (lf 3375485) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 7084360467899201519662) (lf 130304812884109) (lf 130304812884109)) (node (lf 16175079569) (lf 8191047997842755108872) (lf 16175079569) (lf 16175079569)) (node (lf 62129856946225) (lf 8781713150650979549278) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 990866692798906376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 96766418878476) (lf 6376087579) (lf 6376087579)) (lf 16980599019)) (node (node (lf 87421577519247) (lf 1144039659342381156) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 990876586591281178) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 120955809267726) (lf 15101321437) (lf 15101321437)) (lf 3162395))) (node (node (node (lf 303109) (lf 3244381) (lf 303109) (lf 303109)) (node (lf 101716168319113) (lf 9371756724247253647390) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358554259650) (lf 1112511168515915868) (lf 125358554259650) (lf 125358554259650)) (node (lf 62129722712165) (lf 8191345257408394657840) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9961593105863866925062) (lf 107215269789760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 7084387492795500675124) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995625029) (lf 8707655911099364409352) (lf 51132995625029) (lf 51132995625029)) (lf 2056439)) (node (node (lf 85232590957988797898440714) (lf 756690508969213980) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 806234502648332300) (lf 2023609) (lf 2023609)) (node (lf 68725718605853) (lf 8781641047976964751372) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180253)) (node (node (lf 6509797401) (lf 7822176175558769311768) (lf 6509797401) (lf 6509797401)) (node (lf 106115557187757) (lf 891802890870874148) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162520101) (lf 96767358402586) (lf 59930162520101) (lf 59930162520101)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3408231) (lf 2617368583) (lf 2617368583)) (node (lf 128655344107682) (lf 9297942731852075089960) (lf 128655344107682) (lf 128655344107682)) (node (lf 180324806475784) (lf 16577708126) (lf 180324806475784) (lf 180324806475784)) (node (lf 139104127590573) (lf 129754989428796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879456911) (lf 963877533110681628) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795126824) (lf 8855464081656258527296) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104419007622332438) (lf 8707754990291166740488) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566517)) (node (node (lf 1946378253) (lf 783718703803252776) (lf 1946378253) (lf 1946378253)) (node (lf 8120639529) (lf 806229005224329230) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 7231862345302922264590) (lf 139103053717661) (lf 139103053717661)) (lf 1148555360443678910)) (node (node (lf 29139809902627) (lf 9371900836136794882072) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808194401697948) (lf 891811144321777712) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547845) (lf 8707863086577828479002) (lf 16443547845) (lf 16443547845)) (lf 3326257)))) (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 7084324429206577840156) (lf 3154452519) (lf 3154452519)) (node (lf 4362592305) (lf 891820490371940420) (lf 4362592305) (lf 4362592305)) (node (lf 15504023721) (lf 107763145932836) (lf 15504023721) (lf 15504023721))) (node (node (lf 9740205152083657170948) (lf 3506547) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906218149) (lf 7084387488397454164012) (lf 15906218149) (lf 15906218149)) (node (lf 1695943) (lf 6936615357632695353352) (lf 1695943) (lf 1695943)) (node (lf 132507192090855) (lf 8707863110767084290118) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981059645553180690) (lf 107214061240366) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 434227) (lf 1112479277041090568) (lf 434227) (lf 434227)) (node (lf 136354475983060) (lf 8191048000041778364428) (lf 136354475983060) (lf 136354475983060)) (lf 1693419988264583224)) (node (node (lf 120958896808090) (lf 864793392700719162) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819325083) (lf 1112519959374577678) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099679) (lf 8191237152325639897102) (lf 122610245099679) (lf 122610245099679)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 8486367050803601473564) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 1112511167039520838) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 8707709976285125509168) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988890263601156) (lf 3359103) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026184060967) (lf 9150422825756193669166) (lf 61026184060967) (lf 61026184060967)) (node (lf 131956429406352) (lf 6493992579054663139336) (lf 131956429406352) (lf 131956429406352)) (lf 16175194289)) (node (node (lf 1253401) (lf 131954482479176) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 999873892053663752) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832853203) (lf 8117450174931155845132) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 855771350710796430) (lf 6420169582758764707864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221912093) (lf 1112511164086730778) (lf 35738221912093) (lf 35738221912093)) (node (lf 1859683) (lf 8781713106670514438158) (lf 1859683) (lf 1859683)) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 11879653513) (lf 8265006123018195828766) (lf 11879653513) (lf 11879653513)) (node (lf 1630279) (lf 1112519964609069148) (lf 1630279) (lf 1630279)) (node (lf 62129722662957) (lf 8707863098672456384560) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938911367) (lf 123158389719136) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452239) (lf 9150449850652492824628) (lf 16040452239) (lf 16040452239)) (node (lf 6241820741) (lf 7305757404690416893960) (lf 6241820741) (lf 6241820741)) (lf 2056371)) (node (node (lf 120409073885339) (lf 85771571232796) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564839) (lf 891811141905858572) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 129751768203276) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527037)) (node (node (lf 1297089471254331416) (lf 7822194189957278826520) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 139100906021045) (lf 1112510065246175268) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328208785445) (lf 8191237158922709663770) (lf 64328208785445) (lf 64328208785445)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 7084387486198430908456) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 15838666860) (lf 876635) (lf 876635)) (node (lf 1135037413930598572) (lf 8707755023276515573828) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456905) (lf 1116978477548462108) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526737) (lf 9372062987713613070400) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038151) (lf 8707854069482969071624) (lf 14967038151) (lf 14967038151)) (lf 16712114357)) (node (node (lf 237581) (lf 1144006673993547816) (lf 237581) (lf 237581)) (node (lf 16711622837) (lf 1112479277443743758) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 8707601871202370748430) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162371)) (node (node (lf 55528894308389) (lf 6198817663272125448220) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 1062947930162167856) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 129752707727386) (lf 134706081079461) (lf 134706081079461)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 11342766243) (lf 9297933718055750565916) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238779568176) (lf 999906877402497092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16712081637) (lf 8781541981979301953572) (lf 16712081637) (lf 16712081637))) (node (node (lf 92918464454789) (lf 3408249) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 8707502788712033533960) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 129755660517446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080563219) (lf 1035935128759353396) (lf 2080563219) (lf 2080563219)) (node (lf 1482931) (lf 846751500763291656) (lf 1482931) (lf 1482931)) (node (lf 136354475966616) (lf 7231862344203410636812) (lf 136354475966616) (lf 136354475966616)) (lf 8523849851)) (node (node (lf 2080595983) (lf 1135012668878323776) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026805) (lf 16577052686) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 8117459183229922230286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 10920724715757726105608) (lf 9371810766343270563868) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1728707) (lf 1071965574978715718) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 8191237171017337569328) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 8486367060699206123566) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107619411) (lf 8117306057544056471560) (lf 6107619411) (lf 6107619411)) (lf 16175177905)) (node (node (lf 466969) (lf 1117015860944044099) (lf 466969) (lf 466969)) (node (lf 1098981675319574692) (lf 1071955126732570632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846151899) (lf 107761535320076) (lf 16846151899) (lf 16846151899)) (lf 9372081034554964132026)) (node (node (lf 999903581552427150) (lf 8412417942723020161048) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570810925) (lf 12013748250) (lf 68723570810925) (lf 68723570810925)) (node (lf 106993846205060452603936802) (lf 8117306067439661121562) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3211553))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 15772016813) (lf 8855446048566051340318) (lf 15772016813) (lf 15772016813)) (node (lf 98531217821732469624815622) (lf 16577691740) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429734148749317144620) (lf 130853695766576) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927837190414786694) (lf 139651064135806) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941189365801) (lf 9150449853951027707962) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916741) (lf 103363220307976) (lf 14295916741) (lf 14295916741)) (lf 9224480056518695862450)) (node (node (lf 981886983952629915) (lf 1116978479159509020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 1112511163147206668) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 7231817309306648477710) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1139548161054703804)) (node (node (lf 2617548835) (lf 7084360455804573614104) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138589) (lf 1112511164757819428) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789637) (lf 8191246166121964421146) (lf 15369789637) (lf 15369789637)) (lf 3424553))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 9150449844055423057960) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 6051162634893771505672) (lf 1925327) (lf 1925327)) (node (lf 62129856929839) (lf 8781641078763290329156) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221203) (lf 878307491728326696) (lf 221203) (lf 221203)) (node (lf 106114751766697) (lf 9298122900026426048596) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 8781650052977196253192) (lf 118211661586583) (lf 118211661586583)) (lf 16443547861)) (node (node (lf 6241361933) (lf 1026915282704957484) (lf 6241361933) (lf 6241361933)) (node (lf 16711622825) (lf 846754803257671694) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034719) (lf 7305703364793423233038) (lf 53332690034719) (lf 53332690034719)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 6346436651858344083484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 11812134960) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8191147092427720228900) (lf 1892455) (lf 1892455)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 7822230220953321111580) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118384) (lf 16577495108) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1117024664420122792) (lf 8781641061171104284708) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 756688309476966532) (lf 3506553) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577741) (lf 9371810775139363586092) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972559) (lf 6493947543058389352456) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762365821102) (lf 122060555403356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 891811141637423112) (lf 1482805) (lf 1482805)) (node (lf 8255152219) (lf 90169349013516) (lf 8255152219) (lf 8255152219)) (lf 8523833435)) (node (node (lf 6375596047) (lf 1008922874427998292) (lf 6375596047) (lf 6375596047)) (node (lf 33539064504365) (lf 891797393312735258) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 108861181181966) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 8855446047466539712540) (lf 11342766217) (lf 11342766217)) (node (lf 11953868501719538221060) (lf 13288529990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958123) (lf 8191246178216592326704) (lf 1958123) (lf 1958123))) (node (node (lf 94568470151309) (lf 107212853870620) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702671) (lf 9150593962542034059310) (lf 11879702671) (lf 11879702671)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (lf 2056437)) (node (node (lf 1269787) (lf 774702708455473176) (lf 1269787) (lf 1269787)) (node (lf 1515699) (lf 9127780360) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 8781541968785162420236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366109)) (node (node (lf 4362330137) (lf 8264852997332330070040) (lf 4362330137) (lf 4362330137)) (node (lf 95509714830349899919622172) (lf 806241101328810020) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 7305703371390492999706) (lf 15504007331) (lf 15504007331)) (lf 3359011))) (node (node (node (lf 1543577607) (lf 3391845) (lf 1543577607) (lf 1543577607)) (node (lf 15772115107) (lf 8412490009113151242280) (lf 15772115107) (lf 15772115107)) (node (lf 1035941177349128326) (lf 1071978769118249054) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057873069) (lf 108864268189756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316511015053) (lf 878297595318222876) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416605737) (lf 1080969471201968192) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416773) (lf 8781532959386884407304) (lf 16443416773) (lf 16443416773)) (lf 8121131093)) (node (node (lf 237595) (lf 783713206245113886) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 1112519959240359948) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 8781343811501069385742) (lf 139103053766813) (lf 139103053766813)) (lf 1139544861982818492)) (node (node (lf 15235063971) (lf 1143997876692123672) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 12013830180) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 8191345245313766752282) (lf 125909316706469) (lf 125909316706469)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 9298113868637915480104) (lf 59927477723149) (lf 59927477723149)) (node (lf 128657491869890) (lf 8117197971152999383048) (lf 128657491869890) (lf 128657491869890)) (node (lf 69826572574767) (lf 122058944790596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 1112466082901360648) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150809) (lf 130851011411976) (lf 14430150809) (lf 14430150809)) (lf 1040503)) (node (node (lf 6241624093) (lf 963865987433283630) (lf 6241624093) (lf 6241624093)) (node (lf 11585104751533025091634) (lf 990869989521514510) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451359) (lf 96766553096206) (lf 69825364451359) (lf 69825364451359)) (lf 3260681)) (node (node (lf 95119098552483) (lf 7822176177757792567324) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 990895278289027123) (lf 17114341567) (lf 17114341567)) (node (lf 16040911075) (lf 8117414159328276348964) (lf 16040911075) (lf 16040911075)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 9371702679952213475356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 8191237164420267802660) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740205143286557491204) (lf 3391859) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906250925) (lf 7084360466799689891884) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 5682236760618164142088) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 8707854103567829532742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704687645) (lf 1080971124496269356) (lf 5704687645) (lf 5704687645)) (node (lf 8855301943827497287824) (lf 738665109102297096) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101239449) (lf 6493947545257412608012) (lf 15101239449) (lf 15101239449)) (lf 2023655)) (node (node (lf 121508719730829) (lf 864790094165835828) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107355) (lf 1062947927880466446) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862871) (lf 103363622961166) (lf 140202833862871) (lf 140202833862871)) (lf 3244301))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 7896071240443822080028) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 999907975236206643) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 8781713118765142343716) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 9150395804158429397038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107962574) (lf 8707556831907562078216) (lf 16107962574) (lf 16107962574)) (node (lf 16175194349) (lf 129757271130206) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546503) (lf 1135014321366990912) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447589) (lf 1112510063367127048) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586587) (lf 8117414146134136815628) (lf 6107586587) (lf 6107586587)) (lf 16980599003)) (node (node (lf 122606218076303) (lf 5829873772398985314328) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 990890334647713818) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 8707863079980758712334) (lf 15101321437) (lf 15101321437)) (lf 3195163))) (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 864777994706092062) (lf 12416524453) (lf 12416524453)) (node (lf 116561454579844) (lf 1062970470351863900) (lf 116561454579844) (lf 116561454579844)) (node (lf 68727060930667) (lf 8707854091473201627184) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593105864873598986) (lf 13087408200) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11745419407) (lf 9297996781644673400884) (lf 11745419407) (lf 11745419407)) (node (lf 6241820755) (lf 8781442887394336833544) (lf 6241820755) (lf 6241820755)) (lf 2023603)) (node (node (lf 102815008792731) (lf 774704907478728732) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 806241099718197260) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 120955675049996) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221)) (node (node (lf 6510092317) (lf 7895963151853741735960) (lf 6510092317) (lf 6510092317)) (node (lf 106115557187741) (lf 891811143516471332) (lf 106115557187741) (lf 106115557187741)) (node (lf 55531981545509) (lf 103364428267546) (lf 55531981545509) (lf 55531981545509)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3424615) (lf 4764852231) (lf 4764852231)) (node (lf 128655344124066) (lf 6862999535715749363752) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 1071986465699643500) (lf 745551) (lf 745551)) (node (lf 1135039063399416036) (lf 130854501072956) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 97316510998665) (lf 1008913529384468508) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124835161333678124) (lf 9298194946625347829824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248573974) (lf 8781541966586139164680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7852564565)) (node (node (lf 4093878299) (lf 837761899331797032) (lf 4093878299) (lf 4093878299)) (node (lf 12953526453) (lf 738668407637180430) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520916) (lf 7305649321597894688782) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1148555360443547838)) (node (node (lf 55528894275619) (lf 9150548914451132366872) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401632412) (lf 990888681219186736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443547813) (lf 8781650062872800903194) (lf 16443547813) (lf 16443547813)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 774704902646890524) (lf 6912548903) (lf 6912548903)) (node (lf 35738222010417) (lf 891820486345408580) (lf 35738222010417) (lf 35738222010417)) (node (lf 16712081639) (lf 8117459195324550135844) (lf 16712081639) (lf 16712081639))) (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992653) (lf 8264979109117012951084) (lf 12684992653) (lf 12684992653)) (node (lf 1827023) (lf 7231763262812585050120) (lf 1827023) (lf 1827023)) (node (lf 140203907735787) (lf 8781650087062056714310) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981059645553131524) (lf 1080971124630487086) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 483379) (lf 792708304630841352) (lf 483379) (lf 483379)) (node (lf 123159665344664) (lf 84671790792716) (lf 123159665344664) (lf 123159665344664)) (lf 2040053)) (node (node (lf 120958896808076) (lf 1135009370343440442) (lf 120958896808076) (lf 120958896808076)) (node (lf 16845856923) (lf 9529876494) (lf 16845856923) (lf 16845856923)) (node (lf 140202699612319) (lf 8707745986390446866446) (lf 140202699612319) (lf 140202699612319)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 8855301932278463594524) (lf 31339370061833) (lf 31339370061833)) (node (lf 811075) (lf 1062958370958917683) (lf 811075) (lf 811075)) (node (lf 8255299691) (lf 103365904662576) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206988891270258698) (lf 3383707) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 9297996778346138517550) (lf 34637904994319) (lf 34637904994319)) (node (lf 16107962512) (lf 6936714436824497684488) (lf 16107962512) (lf 16107962512)) (lf 16175194289)) (node (node (lf 204823) (lf 1008922877850550356) (lf 204823) (lf 204823)) (node (lf 9002857885867424759972) (lf 1112511162878771208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 8191237151226128269324) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 999886538786652302) (lf 6641530511643681980440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311917) (lf 1062947928685772826) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 129751902421006) (lf 6913040483) (lf 6913040483)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 8412580075608140677150) (lf 12416524425) (lf 12416524425)) (node (lf 56630687899719) (lf 14764703795) (lf 56630687899719) (lf 56630687899719)) (node (lf 68727060930605) (lf 8781650074967428808752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 125357412974692) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 9298023803242437673012) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852499029) (lf 8117414143935113560072) (lf 7852499029) (lf 7852499029)) (lf 1859795)) (node (node (lf 120409073901723) (lf 954848892573876252) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 990890333708189708) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 130851279847436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664395965)) (node (node (lf 1297089473536049180) (lf 783709902878392344) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 103916399599773) (lf 999889283538378788) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604257418382426148) (lf 8781532969282489057306) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 9297996775047603634216) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063621130) (lf 15972810803) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135039063399366828) (lf 8781541999571487998020) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 792713258540826760) (lf 1144021518205829148) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849709) (lf 9372081002112122585152) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038103) (lf 8781641045777941495816) (lf 14967038103) (lf 14967038103)) (lf 16980549861)) (node (node (lf 499741) (lf 810742500590780460) (lf 499741) (lf 499741)) (node (lf 12953526441) (lf 792711603165724686) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 8781388847497343172622) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3195139)) (node (node (lf 55528894341157) (lf 6346391615862070296604) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 1071955129416925232) (lf 4362592287) (lf 4362592287)) (node (lf 130307497435301) (lf 130852219371546) (lf 130307497435301) (lf 130307497435301)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 6862999529118679597084) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 1071964475467087940) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175112361) (lf 108862657576996) (lf 16175112361) (lf 16175112361))) (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 8486367059599694495788) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 8781289765007005958152) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 130855172161606) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838659603) (lf 878307492936286266) (lf 5838659603) (lf 5838659603)) (node (lf 1532083) (lf 846775145363636232) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 8117306059743079727116) (lf 1794139) (lf 1794139)) (lf 8389615723)) (node (node (lf 6375596059) (lf 125353990062152) (lf 6375596059) (lf 6375596059)) (node (lf 35738222026797) (lf 738675004706947098) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 8191246159524894654478) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145800) (lf 1080949679992668188) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1859779) (lf 1112519963132674118) (lf 1859779) (lf 1859779)) (node (lf 1941739) (lf 8707746005082144538672) (lf 1941739) (lf 1941739))) (node (node (lf 95118293049477) (lf 116561319460875) (lf 95118293049477) (lf 95118293049477)) (node (lf 61027123585039) (lf 9298023799943902789678) (lf 61027123585039) (lf 61027123585039)) (node (lf 102157552558725185994768402) (lf 8191093033839028895752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1974449)) (node (node (lf 10268893321) (lf 1144046255204073483) (lf 10268893321) (lf 10268893321)) (node (lf 466995) (lf 1112519958971924488) (lf 466995) (lf 466995)) (node (lf 14967070875) (lf 8117459182130410602508) (lf 14967070875) (lf 14967070875)) (lf 2072701)) (node (node (lf 2080612377) (lf 9150287705672744402968) (lf 2080612377) (lf 2080612377)) (node (lf 68723570810909) (lf 10335739930) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 8191093043734633545754) (lf 15504023779) (lf 15504023779)) (lf 3244321))) (node (node (node (lf 882795696314450053) (lf 3514795) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15772115117) (lf 9371954882630858309662) (lf 15772115117) (lf 15772115117)) (node (lf 98531217821735768159698950) (lf 1062971569863491678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314407980) (lf 7305793462074738245692) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 878287699444989976) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 35737416622121) (lf 9298023806540972556346) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 7305793433487435923464) (lf 121510330785989) (lf 121510330785989)) (lf 2007157)) (node (node (lf 981886983818403986) (lf 1134992877669023772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 1062947927746248716) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441811996) (lf 7305604285601620901902) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1139548161054572732)) (node (node (lf 6644080675) (lf 7084387477402337886232) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 1062947929356861476) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 8707755000186771390490) (lf 15369789605) (lf 15369789605)) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 9298023796645367906344) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794243) (lf 6493884492663606050824) (lf 1794243) (lf 1794243)) (node (lf 69826572574823) (lf 120959433146436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 679955) (lf 1080971124227833896) (lf 679955) (lf 679955)) (node (lf 97318390276241) (lf 135800021213210) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 122054918258696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443547829)) (node (node (lf 6241624093) (lf 810743600102408238) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 1112492471583473678) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8117360104038119899150) (lf 69825498701911) (lf 69825498701911)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 6641584557038233780252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575611) (lf 16577331248) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 8707655926492527198244) (lf 61029808365639) (lf 61029808365639)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 8412526031313100505116) (lf 11745419399) (lf 11745419399)) (node (lf 106115624304824) (lf 990900775847247923) (lf 106115624304824) (lf 106115624304824)) (node (lf 131956832239784) (lf 120957285662756) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 756688309946753158) (lf 3539321) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 103915460010125) (lf 1080958476085690412) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 7231817306008113594376) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762097385646) (lf 8781713149551467921500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 4094107701) (lf 891787500996575240) (lf 4094107701) (lf 4094107701)) (node (lf 6241869851) (lf 6936768482219049484300) (lf 6241869851) (lf 6241869851)) (lf 8523833403)) (node (node (lf 6375858207) (lf 1135023663994601556) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504349) (lf 891811142845382682) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 8191345238716696985614) (lf 1843297) (lf 1843297)) (lf 3227925))) (node (node (node (lf 106501) (lf 3539291) (lf 106501) (lf 106501)) (node (lf 101716705222821) (lf 9298239962830412316700) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940559313576148996) (lf 16577511494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925347) (lf 8707755012281399296048) (lf 1925347) (lf 1925347))) (node (node (lf 94568470126724) (lf 92368640958504) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040468655) (lf 9150620984139798331438) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 7305703361494888349704) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 85231410240267290920763402) (lf 810731505474502680) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 16577003528) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 6509813785) (lf 8486213926217247342616) (lf 6509813785) (lf 6509813785)) (node (lf 95509714816837451367415836) (lf 846766893926080548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8634112179769926238370) (lf 8117360110635189665818) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391779))) (node (node (node (lf 2617319431) (lf 3457381) (lf 2617319431) (lf 2617319431)) (node (lf 102266259734690) (lf 6641611585233067819048) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466157489704943750) (lf 1071978765091717214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 8781641074365243818044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956877) (lf 864776894858919964) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672361) (lf 8265096213702441074752) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364932) (lf 107761266884616) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131061)) (node (node (lf 1946378253) (lf 864777999537930270) (lf 1946378253) (lf 1946378253)) (node (lf 8120639541) (lf 12013633548) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 84671925010446) (lf 139103322218709) (lf 139103322218709)) (lf 2089087)) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 139100905971869) (lf 16577232932) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443613413) (lf 8707854079378573721626) (lf 16443613413) (lf 16443613413)) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 3309935) (lf 22541666164743) (lf 22541666164743)) (node (lf 11068532865974057410596) (lf 9150593959243499175976) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695823) (lf 8190984947447971807240) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 8781713136357328388164) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 945853788618670227) (lf 107213927022636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607889) (lf 806222407751811080) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950551) (lf 8117206980551277395980) (lf 16711950551) (lf 16711950551)) (lf 974951)) (node (node (lf 51131384569869) (lf 1026916382216585262) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 990890333842407438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 7231970431693979353102) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3293449)) (node (node (lf 95119098552453) (lf 8264898035527627112476) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 1112510066856788028) (lf 12819325103) (lf 12819325103)) (node (lf 15504007367) (lf 8707709969688055742500) (lf 15504007367) (lf 15504007367)) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 8707745998485074772004) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205152082650513412) (lf 3424627) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992677) (lf 8264952087519248678956) (lf 12684992677) (lf 12684992677)) (node (lf 6375989263) (lf 6051171642093026263048) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 8781641079862801956934) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10182836931263069306884) (lf 1135014320024813612) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8855301943827363070096) (lf 806234502379896840) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711852185) (lf 7231817308207136849932) (lf 16711852185) (lf 16711852185)) (lf 2023639)) (node (node (lf 103364630364300) (lf 954862086713409588) (lf 103364630364300) (lf 103364630364300)) (node (lf 16845873339) (lf 1071955127135223822) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862815) (lf 7305793436785970806798) (lf 140202833862815) (lf 140202833862815)) (lf 3260685))) (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 999907980940656710) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 15034073232) (lf 8781343808202534502408) (lf 15034073232) (lf 15034073232)) (node (lf 16175194349) (lf 130856782774366) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429708439) (lf 1144021520621748288) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025317) (lf 999873890375589896) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 8707709956493916209164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980598971)) (node (node (lf 122608365592731) (lf 6198808653873847435288) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977629) (lf 990876588403556378) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 8781650056275731136526) (lf 1843423) (lf 1843423)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 7822284265248361283614) (lf 11342749833) (lf 11342749833)) (node (lf 125357547602052) (lf 1112518865097424988) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792478821) (lf 8781641067768174051376) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 81605370723245044522893318) (lf 116561319952468) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819226767) (lf 8265006135112823734324) (lf 12819226767) (lf 12819226767)) (node (lf 5704933445) (lf 96766150443016) (lf 5704933445) (lf 5704933445)) (lf 2056419)) (node (node (lf 120407194837147) (lf 810733704497758236) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466535) (lf 846775145632071692) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 8707863078881247084556) (lf 53332555767837) (lf 53332555767837)) (lf 139105067049149)) (node (node (lf 6510092313) (lf 6641602569237720039448) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472891) (lf 990882084149420068) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 7305793443383040573466) (lf 64328745918533) (lf 64328745918533)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 15838576691) (lf 647179) (lf 647179)) (node (lf 1080994218402152620) (lf 8117459212916736180292) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731940489) (lf 1035935127148740636) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678120) (lf 9371981922920320254016) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967038163) (lf 108860778528776) (lf 14967038163) (lf 14967038163)) (lf 7852564533)) (node (node (lf 6241361947) (lf 864783497096069160) (lf 6241361947) (lf 6241361947)) (node (lf 12416622761) (lf 806234502782550030) (lf 12416622761) (lf 12416622761)) (node (lf 1008927827197329564) (lf 8117306060842591354894) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1148553160883421374)) (node (node (lf 55528357437477) (lf 9298122867041077215256) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 999895880608145456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369543845) (lf 122056126218266) (lf 15369543845) (lf 15369543845)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3227973) (lf 286727) (lf 286727)) (node (lf 6912532515) (lf 8412490002516081475612) (lf 6912532515) (lf 6912532515)) (node (lf 4362575921) (lf 999906875724562483) (lf 4362575921) (lf 4362575921)) (node (lf 16175128745) (lf 8191246171619522560036) (lf 16175128745) (lf 16175128745))) (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349229) (lf 9297996777246626889772) (lf 15906349229) (lf 15906349229)) (node (lf 1958095) (lf 8117206978352254140424) (lf 1958095) (lf 1958095)) (node (lf 132507192058031) (lf 122059079008326) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645553180676) (lf 878307492533633076) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 417827) (lf 806241099449761800) (lf 417827) (lf 417827)) (node (lf 1117015867253227672) (lf 6493992581253686394892) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2039993)) (node (node (lf 1302559) (lf 105562780532800) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 12013649934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 8781532962685419290638) (lf 140202699579551) (lf 140202699579551)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 9150449837458353291292) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1614019) (lf 1062958375723958342) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 7305793455477668479024) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61027123601455) (lf 7822284274044454305838) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839167571) (lf 7231862342004387381256) (lf 5839167571) (lf 5839167571)) (lf 1974509)) (node (node (lf 1677910025) (lf 1135023667417153620) (lf 1677910025) (lf 1677910025)) (node (lf 1098981675520925874) (lf 1062947927477813256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853147) (lf 8707745985290935238668) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 999903581552459926) (lf 7084252369413516525592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311901) (lf 1071955127940530202) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181475939) (lf 130851414065166) (lf 7181475939) (lf 7181475939)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9371810767442782191646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98530627489893313900199942) (lf 14765416540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792429613) (lf 122057602613296) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206245908614) (lf 126456924602470) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715618958) (lf 9371810779537410097204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852433477) (lf 8191201120230085984264) (lf 7852433477) (lf 7852433477)) (lf 1859763)) (node (node (lf 837756402579759250) (lf 1008892088102420508) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 1112510063635562508) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 6051225688587089690638) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104127525053)) (node (node (lf 1297089473536032792) (lf 8412499007516312977432) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139100906021037) (lf 999897534573559844) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604253569890156580) (lf 107762474844186) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375401))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350157) (lf 7822284270745919422504) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695939) (lf 15973376110) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 97318524493969) (lf 1117015860944044104) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430036119) (lf 120955406614536) (lf 14430036119) (lf 14430036119)) (lf 16980549845)) (node (node (lf 761885) (lf 837764098355052588) (lf 761885) (lf 761885)) (node (lf 12953526425) (lf 846754799298174990) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 90169483231246) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 88253503491431971867082756) (lf 7084261378811794538524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 11811577904) (lf 8523358271) (lf 8523358271)) (node (lf 134705543946405) (lf 7231916400593078714404) (lf 134705543946405) (lf 134705543946405)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 7084360458003596869660) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 13154803780) (lf 106115557171377) (lf 106115557171377)) (node (lf 16712081577) (lf 8191345250811324891172) (lf 16712081577) (lf 16712081577))) (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511117) (lf 8855301941074556616748) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893165199) (lf 78074452492296) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017710) (lf 8707863122861712195676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 954870335869190202) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 882803942382665736) (lf 1466531) (lf 1466531)) (node (lf 6376104027) (lf 8191093036038052151308) (lf 6376104027) (lf 6376104027)) (lf 8389615707)) (node (node (lf 2080563215) (lf 131951059927112) (lf 2080563215) (lf 2080563215)) (node (lf 35738222026781) (lf 792718200235491354) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 8707754993589701623822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326223))) (node (node (node (lf 73733) (lf 3490135) (lf 73733) (lf 73733)) (node (lf 11342766245) (lf 8855392004271011168284) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 13288128563) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 107763951239216) (lf 16040943843) (lf 16040943843))) (node (node (lf 85771571798148) (lf 107212585435160) (lf 85771571798148) (lf 85771571798148)) (node (lf 11879702695) (lf 1080959575597318190) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 8707601867903835865096) (lf 14430150867) (lf 14430150867)) (lf 111830139851395718072385586)) (node (node (lf 12416393353) (lf 702645114417414168) (lf 12416393353) (lf 12416393353)) (node (lf 417831) (lf 9127223304) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 8191246158425383026700) (lf 14698569883) (lf 14698569883)) (lf 68727732019293)) (node (node (lf 4362330141) (lf 9297861658262689251352) (lf 4362330141) (lf 4362330141)) (node (lf 68723570745373) (lf 16577151002) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 8707601877799440515098) (lf 15772459235) (lf 15772459235)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 12550791331) (lf 6641602578033813061672) (lf 12550791331) (lf 12550791331)) (node (lf 1035945575865442498) (lf 1062971565836959838) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590572) (lf 107764756545596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927837191354310790) (lf 954846689523597323) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62125695688745) (lf 9371810782835944980538) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 8117450172732132589576) (lf 14832804037) (lf 14832804037)) (lf 8389599349)) (node (node (lf 981886983952621714) (lf 756691608480841758) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 1112518859728715788) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890978005) (lf 8117261024846317568014) (lf 123709890978005) (lf 123709890978005)) (lf 1139548160517701820)) (node (node (lf 10699552943005363372067) (lf 8265006119719660945432) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557073053) (lf 1112518861339328548) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681093) (lf 8781541976481743814682) (lf 130307497681093) (lf 130307497681093)) (lf 3522857))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 9371810772940340330536) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925315) (lf 6936606350433440595976) (lf 1925315) (lf 1925315)) (node (lf 62129856897103) (lf 8707863109667572662340) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5570224147) (lf 1116985074618228776) (lf 5570224147) (lf 5570224147)) (node (lf 132503030833321) (lf 135802302988339) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101255893) (lf 8781713103371979554824) (lf 15101255893) (lf 15101255893)) (lf 16443416757)) (node (node (lf 4093878285) (lf 837765197866680366) (lf 4093878285) (lf 4093878285)) (node (lf 34638710399003) (lf 882803942785318926) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701903) (lf 8191147080333092323342) (lf 69825498701903) (lf 69825498701903)) (lf 3211529)) (node (node (lf 88255274414894044026257412) (lf 6862945485923151052828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 882808893070671932) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219110) (lf 96768029491236) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 7084387479601361141788) (lf 15503581351) (lf 15503581351)) (node (lf 106115624304816) (lf 990900781685899334) (lf 106115624304816) (lf 106115624304816)) (node (lf 136354878750888) (lf 8707863092075386617892) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 756688309946753156) (lf 3187075) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130304812884133) (lf 1135001672419442732) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101190289) (lf 7305604282303086018568) (lf 15101190289) (lf 15101190289)) (node (lf 9372022478413690945710) (lf 129757136912476) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429659287) (lf 1026927930309902400) (lf 14429659287) (lf 14429659287)) (node (lf 3825639461) (lf 990866690986631176) (lf 3825639461) (lf 3825639461)) (node (lf 6376087635) (lf 7231916387398939181068) (lf 6376087635) (lf 6376087635)) (lf 8255135803)) (node (node (lf 52228882915343) (lf 1135030261064368224) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 891797396601225242) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 8707854072781503954958) (lf 6510338141) (lf 6510338141)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 6346436652957855711262) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 999920069864292403) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056427) (lf 8781541988576371720240) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 107213927612460) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 9298194936729743179822) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 8117360100739585015816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007251)) (node (node (lf 85232590831888008332066826) (lf 864774701003046936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 806222408020246540) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 8191345237617185357836) (lf 68725987057755) (lf 68725987057755)) (lf 14020088513050675347516)) (node (node (lf 6510092319) (lf 8855148807692109463576) (lf 6510092319) (lf 6510092319)) (node (lf 95509714830349899516968988) (lf 846775147242684452) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 8707655920994969059354) (lf 1876069) (lf 1876069)) (lf 3457315))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (node (lf 128654538801314) (lf 7084333443002902364200) (lf 128654538801314) (lf 128654538801314)) (node (lf 40136939708425) (lf 1112519964743286878) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 120958896275516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316511015049) (lf 878307490923020316) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446953) (lf 8855392024062220468288) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 8117459179931387346952) (lf 1761367) (lf 1761367)) (lf 8389566565)) (node (node (lf 4093878299) (lf 86871082860574) (lf 4093878299) (lf 4093878299)) (node (lf 4362543145) (lf 16577036300) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 6493992582353198022670) (lf 123709890928797) (lf 123709890928797)) (lf 14093884496544902398014)) (node (node (lf 1859747) (lf 8855392002071987912728) (lf 1859747) (lf 1859747)) (node (lf 139100905906333) (lf 846773490995847216) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 8781641055673546145818) (lf 15906676933) (lf 15906676933)) (lf 3260721))) (node (node (node (lf 40134925950983) (lf 3342703) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879686309) (lf 9298167911833444024360) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 8707493781512778776584) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 129755526299716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704687635) (lf 954870334929666092) (lf 5704687635) (lf 5704687635)) (node (lf 8855301943827497320616) (lf 693629112828510216) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255833) (lf 8190993956846249820172) (lf 15101255833) (lf 15101255833)) (lf 974935)) (node (node (lf 103914386186381) (lf 1035923581471342638) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104751532957909018) (lf 1112510063769780238) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 7305757407988951777294) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326217)) (node (node (lf 6641602578041397330052) (lf 8412471988117571960860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 1071960077420576828) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 103365099356196) (lf 16040911047) (lf 16040911047)) (lf 3309885))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 6862963500321660567580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 891820483057057843) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 8781532974780047196196) (lf 16175128805) (lf 16175128805))) (node (node (lf 9740205152083657170950) (lf 3473779) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11611185293) (lf 9297969755648862617644) (lf 11611185293) (lf 11611185293)) (node (lf 7449731087) (lf 6493893499862860808200) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332299202606) (lf 120959567364166) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182981046451145162756) (lf 878307492130979886) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466419) (lf 738665113665699848) (lf 1466419) (lf 1466419)) (node (lf 16711950489) (lf 8117261023746805940236) (lf 16711950489) (lf 16711950489)) (lf 206716307161204)) (node (node (lf 120956816408716) (lf 1135006071808557108) (lf 120956816408716) (lf 120956816408716)) (node (lf 138001394393243) (lf 1071934784626606094) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 8117450176030667472910) (lf 140202699612375) (lf 140202699612375)) (lf 3293453))) (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 8412580074508629049372) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 999907976914124870) (lf 581699) (lf 581699)) (node (lf 7315742819) (lf 130852890460196) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206980094170578948) (lf 3506557) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189316623) (lf 7084387489496965791790) (lf 26941189316623) (lf 26941189316623)) (node (lf 16107815056) (lf 84671522357256) (lf 16107815056) (lf 16107815056)) (node (lf 1974511) (lf 130857722298476) (lf 1974511) (lf 1974511))) (node (node (lf 7895918115861830975622) (lf 123158389325896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 999897532694511624) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 103363488743436) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 122608365592719) (lf 6346382606463792283672) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 999897533902471194) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843421) (lf 122055320911886) (lf 1843421) (lf 1843421)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (node (lf 12416589993) (lf 7896071241543333707806) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276495052932) (lf 1071977669606621276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930661) (lf 120958090969136) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938927759) (lf 117660831580246) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040583343) (lf 8412580087702768582708) (lf 16040583343) (lf 16040583343)) (node (lf 64327672045637) (lf 7231970428395444469768) (lf 64327672045637) (lf 64327672045637)) (lf 2056403)) (node (node (lf 102814874558611) (lf 864776900026302492) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466519) (lf 882803942651101196) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 122055186694156) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 1297071879068287000) (lf 7084324427007554584600) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 103916399665309) (lf 990890335318802468) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930162274341) (lf 8117450182627737239578) (lf 59930162274341) (lf 59930162274341)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 9297969753449839362088) (lf 33538393350181) (lf 33538393350181)) (node (lf 745539) (lf 15839158380) (lf 745539) (lf 745539)) (node (lf 1135039063399415980) (lf 8191246189211708604484) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11879456909) (lf 1080971123422527516) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661736) (lf 9372026958916594040896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134471) (lf 8191345235418162102280) (lf 14430134471) (lf 14430134471)) (lf 16980582645)) (node (node (lf 51129237069837) (lf 1026913083681701928) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 738668412200583182) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520860) (lf 8191093037137563779086) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9408965512754617893054)) (node (node (lf 29139809902597) (lf 9372062965723380514840) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592315) (lf 999895882286219312) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079493) (lf 8781713113267584204826) (lf 134706081079493) (lf 134706081079493)) (lf 3473717)))) (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 8855211860285916020764) (lf 6912598055) (lf 6912598055)) (node (lf 4362543153) (lf 999906881429028932) (lf 4362543153) (lf 4362543153)) (node (lf 16711999657) (lf 8707755005684329529380) (lf 16711999657) (lf 16711999657))) (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218125) (lf 864785691287486508) (lf 15906218125) (lf 15906218125)) (node (lf 1695887) (lf 8190993954647226564616) (lf 1695887) (lf 1695887)) (node (lf 140203907735759) (lf 8781713137456840015942) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838675991) (lf 954870335466537012) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 1112485874110955528) (lf 417811) (lf 417811)) (node (lf 136354475983000) (lf 6936714439023520940044) (lf 136354475983000) (lf 136354475983000)) (lf 2056315)) (node (node (lf 2080595991) (lf 954868683783176256) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 9530433550) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 107761669537806) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244303))) (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 9298023790048298139676) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1630403) (lf 1062958371697426502) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 8117450194722365145136) (lf 15906726115) (lf 15906726115))) (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060943) (lf 8412580084404233699374) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704933395) (lf 7305649318299359805448) (lf 5704933395) (lf 5704933395)) (lf 16175177905)) (node (node (lf 204809) (lf 1080987068958376032) (lf 204809) (lf 204809)) (node (lf 1098979476296319140) (lf 1112518859460280328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070931) (lf 8781532961585907662860) (lf 14967070931) (lf 14967070931)) (lf 16846119099)) (node (node (lf 999903581552459918) (lf 8264843990133075312664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33538661785629) (lf 1112519960179884058) (lf 33538661785629) (lf 33538661785629)) (node (lf 6778806307) (lf 7305649328194964455450) (lf 6778806307) (lf 6778806307)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 12550791341) (lf 8486511167091189219358) (lf 12550791341) (lf 12550791341)) (node (lf 98531217785703672605851654) (lf 14764925020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 129754184122416) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 927828394321764486) (lf 131954482741360) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450033) (lf 1080962874132201524) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 8781496930589865377800) (lf 14832804051) (lf 14832804051)) (lf 1728691)) (node (node (lf 981871590655615122) (lf 1026906486611935260) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 999897532962947084) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 6493947546356924235790) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139548161054703836)) (node (node (lf 1335331) (lf 9150368770466037219352) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 999889285216452644) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676963) (lf 8117459189826991996954) (lf 15906676963) (lf 15906676963)) (lf 3408169))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 8486367057400671240232) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 5682227753418909384712) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 8191345268403510935620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 188435) (lf 1008913529518686238) (lf 188435) (lf 188435)) (node (lf 132503030849705) (lf 1135039055815114824) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631495) (lf 8707863076682223829000) (lf 122609976631495) (lf 122609976631495)) (lf 16980549813)) (node (node (lf 4093878285) (lf 94567664255020) (lf 4093878285) (lf 4093878285)) (node (lf 12416524441) (lf 846775145766289422) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701915) (lf 7231916388498450808846) (lf 69825498701915) (lf 69825498701915)) (lf 3252619)) (node (node (lf 88255274414894044227608610) (lf 8264852999531353325596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 12013928496) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 8117360116132747804708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 810733699665920028) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 13154312260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136355549855972) (lf 8707854084876131860516) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812916909) (lf 9298023798844391161900) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845519) (lf 6051225685288554807304) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 8781650099156684619868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893331) (lf 107215269199936) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 891787497708085256) (lf 1466515) (lf 1466515)) (node (lf 6241869907) (lf 8707601870102859120652) (lf 6241869907) (lf 6241869907)) (lf 8389615675)) (node (node (lf 4228112399) (lf 138548129792072) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311931) (lf 846761396367941658) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 8781541969884674048014) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 11879653543) (lf 8412724189696705167388) (lf 11879653543) (lf 11879653543)) (node (lf 55531042054213) (lf 13289021510) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846282987) (lf 8117459201921619902512) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567664820356) (lf 85771571191836) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819243183) (lf 8412724199592309817390) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 8781388844198808289288) (lf 14698586323) (lf 14698586323)) (lf 2023669)) (node (node (lf 101165338640520) (lf 756688309945958424) (lf 101165338640520) (lf 101165338640520)) (node (lf 93696104730989123072213014) (lf 12013600776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 8707754992490189996044) (lf 16846119067) (lf 16846119067)) (lf 68727732019261)) (node (node (lf 6509813789) (lf 7084261376612771282968) (lf 6509813789) (lf 6509813789)) (node (lf 95507501207548606221221916) (lf 792723697793630244) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 90170288537626) (lf 15772475619) (lf 15772475619)) (lf 3326241))) (node (node (node (lf 1006706695) (lf 3375461) (lf 1006706695) (lf 1006706695)) (node (lf 15772115119) (lf 774711499716657192) (lf 15772115119) (lf 15772115119)) (node (lf 963883583311200390) (lf 1112518865231642718) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314358828) (lf 8781541995173441486908) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79724190736521) (lf 878288799225069596) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446959) (lf 1008911876090298432) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 8191237149027105013768) (lf 16443482325) (lf 16443482325)) (lf 8121131109)) (node (node (lf 1286173) (lf 774706006990356510) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 1071955127001006092) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 8707556835206096961550) (lf 123709890977949) (lf 123709890977949)) (lf 9335178535360133824700)) (node (node (lf 1351843) (lf 1080947480969412632) (lf 1351843) (lf 1351843)) (node (lf 139101174472861) (lf 1071955128611618852) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 108861986488346) (lf 130307497681061) (lf 130307497681061)) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 8265096200508301541416) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 7305541231908302716936) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 8781650085962545086532) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570256915) (lf 878300894926897196) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 806221308240166920) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711868629) (lf 129751499767816) (lf 16711868629) (lf 16711868629)) (lf 991351)) (node (node (lf 6241361933) (lf 864786795630952494) (lf 6241361933) (lf 6241361933)) (node (lf 67624059232283) (lf 891811142040076302) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825498701855) (lf 8781442890692871716878) (lf 69825498701855) (lf 69825498701855)) (lf 3227913)) (node (node (lf 88255274414894044227608580) (lf 7084306414808068325404) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 891816085010481203) (lf 12953575583) (lf 12953575583)) (node (lf 13208400238163494748198) (lf 7305757420083579682852) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 864776895194464284) (lf 15503515783) (lf 15503515783)) (node (lf 106115624272048) (lf 990900777659367494) (lf 106115624272048) (lf 106115624272048)) (node (lf 136355549855912) (lf 8781650068370359042084) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 6862999539014284247086) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174932113) (lf 8117261021547782684680) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 130856648556636) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 1035935129564659776) (lf 10671546515) (lf 10671546515)) (node (lf 4094074917) (lf 990890333439754248) (lf 4094074917) (lf 4094074917)) (node (lf 8255168603) (lf 8117360102938608271372) (lf 8255168603) (lf 8255168603)) (lf 17114833147)) (node (node (lf 86441664369572064459407374) (lf 1035953268285292644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064438813) (lf 1112497969947000858) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556818524) (lf 8781641049076476379150) (lf 193520556818524) (lf 193520556818524)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3195229) (lf 4630618117) (lf 4630618117)) (node (lf 11879653541) (lf 7084324430306089467934) (lf 11879653541) (lf 11879653541)) (node (lf 11953940565910645915652) (lf 999920075568562268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 108863462883376) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067773902854) (lf 95667175841838) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458762415) (lf 9298276001523035996206) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 8191147077034557440008) (lf 1744981) (lf 1744981)) (lf 2007219)) (node (node (lf 85232590957989897477251082) (lf 711654512695427100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 806229005090111500) (lf 1515671) (lf 1515671)) (node (lf 68725718605909) (lf 8707854071681992327180) (lf 68725718605909) (lf 68725718605909)) (lf 14020088513050675216444)) (node (node (lf 4362313753) (lf 9371657641756916432920) (lf 4362313753) (lf 4362313753)) (node (lf 106115557187765) (lf 882803944261713956) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520133) (lf 8781442897289941483546) (lf 59930162520133) (lf 59930162520133)) (lf 3522851))) (node (node (node (lf 1543626759) (lf 3359079) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124076) (lf 9150368779262130241576) (lf 128655344124076) (lf 128655344124076)) (node (lf 180324806475844) (lf 14899634270) (lf 180324806475844) (lf 180324806475844)) (node (lf 139104396091565) (lf 122058407919676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731956873) (lf 954870333855924252) (lf 9731956873) (lf 9731956873)) (node (lf 11215908654132681343016) (lf 8855446067257749012544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248672278) (lf 8191246156226359771144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566549)) (node (node (lf 6241361947) (lf 774711504548495400) (lf 6241361947) (lf 6241361947)) (node (lf 8120705081) (lf 693632411363393550) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 6936714440123032567822) (lf 139103322218653) (lf 139103322218653)) (lf 1148555360443678942)) (node (node (lf 1351717) (lf 9298113859841822457880) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 882803945067020336) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676901) (lf 120956614574106) (lf 15906676901) (lf 15906676901)) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 7084333445201925619756) (lf 12685025453) (lf 12685025453)) (node (lf 7449731143) (lf 8781280757807751200776) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 130855037943876) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704491033) (lf 1008913530458210348) (lf 5704491033) (lf 5704491033)) (node (lf 8855234388183685070992) (lf 806229004821676040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711868569) (lf 78074720927756) (lf 16711868569) (lf 16711868569)) (lf 2040055)) (node (node (lf 121506572230797) (lf 1144009972528431150) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819341499) (lf 999897533097164814) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664121374) (lf 8117414147233648443406) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178765)) (node (node (lf 8412526040113757855906) (lf 9150341751067296202780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 7305793448880598712356) (lf 16040911015) (lf 16040911015)) (lf 3326269))))))
set_option maxRecDepth 524288 in
private def p32064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92404dc09b00360272819c6eb0ea1110e21684d500a2110a818c73b0a9d3e2602e8f88840f090c1aa41ff840e007c0ff502f896e14e2816c5290da140ae7ba86548fe70cdc40387f28f47227c3d14fbd8c763ef2798c1cd107f3cc441f50298c42187c2d98604a04f1b9c3a84f4d885a012c7a65025885a110a811c6a712413d762ca8f5d0b1d406629981a3203140863ba8781913e1e0280fc5a509454076216805108893ab6097808290f30c4c7564843908621e4407501b8a4e159280cc14f202f008c06750158e521d8a809c73b0ca540461288478a01f3c2c171500d858a0d521c6c31307fa0e32805c2c91d55402639d8990a00f1ccc1dc500586260e32801c2c90c720972800c73b1b413ffe3da81c68f431e84083889d0f2d3ff620682e29ff718f43684ff984a611e27fbc1d704c13fd631c825e8fc320043f04ff3896a1b427f8c6391f05220e44186b49fdf008c0aa4fed804a08027f5c0b1152d3f2616486391f913fa67ec86d09fcf16f4328479995b212844c64089913e1e62043c0890002021a7f2c373076d3f8e3c287b503993f8607284a49fbf1a9c25149d382161e6e446879a93a327441ce89d29fbb1e8444e8808906322544184fdb83ae080a7ecc4330c7611e27eac63d1fa93f5e03280df019d3f5631d86d09fa704bc2318fd1838e3f3e3d0889d0f5d3e961648fa48f6f20043db4fcd88f218de31b86350da13f2e20681ca9f93098c01280d49f8f10b402584449f8b063406a4fc3825e00d407881049f8300ac23c4fbf86e609827dec1dd04c53eb60268fac9f7710cc3684fb9850e3c8a7dbc1d704b53ed6097808094d7075c0fe4a6794d60e445334fb3803a054a78bc2871e2d3e8602681d71f413ec606d8f169ea714cc0aa47fb80ca037c759478990f21fea232c8010f11118e23284631ea53ebe26a85649f5b0a1c05d4fab825e071a3dac8790f693ea631c8f8584c63e1412f4fa7913e20fa7d2c6390d31218e4318895115d3e8e31c84789f430a1c0fe4f9f859218e47914f9d8dda1d427cdc1730a9d3e66216804f0bca11127cbc63904c53e56299814e9f2700cc05445998e0a1c042cc4f918e0a1c042c741a7834e100c06a4f8f83ae00ba160c2c101a13e36054877f113a1e840b08f529f170c641014f89806602127c3c38302a13d2e0ad8f6901e23d2a3d3c8790f4d3e160eb82a29f07075c1314f81850a3dfe0eb82009efb09c47bdcf7101513de639d827902f6194c75c80aa9eef194c7bac87110893dce18b8315005d3dc675c86529edf08a40f64f6d8bfa11627b5c2c901a11f7e42587de9e8f00fc7a34f69813e00ec0b480a69ecf00ec0568eb90ca121c642588708b2f014422345938b2e11bc2c9468f88e211dc2c8468b8d1e1a2c23c4f2b8e020ffc79547638e021d8a7b2c04b088d3d8e188836706593d86041878b8f1622743b94829905211aa3bbc88d0eed3ce625f856291533ce44544f5f8f1a21ae44f886a9ebb04940d44f5b8c2a143a1bdc30b06f53d6645588a89eaf14840ce813c9eab0d2c20f4f5381e204f27a8cf4501513d3e3c6880b913e202a7a6c4d508853d2e09e8f499d7a1dfa7a3c0a708723d163c4880110253d0e1a781a883f71bec0fd47f591561fd27a0c5cf0da13cfe27485909e7b133c36847e58dee0d6c3f24f3b88061a5a1e9c7010e3e1d7a1b1c31107a60d8c377832c9e7322ac44747d390fe1f4a32fc65f0ea9224e44a88929e6f1bac3a9433186220cc2448c65b0ea11f9638483210fca22420d7c405035106ae0d5834b035d3cd60e48f338f023cc644f87b09e5f1b143a74f2d8b4e1592440c5a70ac520ce419886590fe21923b8c77111021ad23f2c8a50fc93cae39587628fd31dc43f483368fa322543e8485f9156217a794c6f3065d0cae188832a865f0c44197437986160de2416c8ab10593c9e38f87609e4b18cc791c1d704b93c860838f1f901e1e7643c879c8eb314b40a7432986220ca23aac7590d721d52210c9f714ca0e6c534441d88420cec20e4f1d809e02d278dc4e908ad3c6614f8f17809a02da78ac86d101b223440644e38dfa138a789c04f0889116621784589e23013c05b4291852202da787c03d04d202a4786c2e11e171e0444f87da8edf02a43c1876f101a10ea784c36308353c1e2a78f058f0a3c0e43c88429e0310942e3804508753bfe31984789dfb18b423c4efb83ba1b4277cc28f0cc93bde35884a89deb20443e4c84b0f913bce352862d0cc93bc60318eef855e0302776c48f094d3bae29984789d6f00f475b80a89dd3123435384a69dcf1cec32a40a9813e02a2772c0e71dbd3b8e35686649dc30114114845d00ba0212060c0a101813b7e14080b69dbb0ae40684edb804a007c76cc249012d3b5e29f86549dab0db420f4815913a2052769c6a10ca13b4619b87e311561fa2767c23d012d3b3609781c89d9700b400f84449d93018c0604ec7848a025a762c6a51d8712342534ec18efe3afe44e878a9d7b22743d04ebb8f46227c3c64eb990e2212c3c34eb783e23ad63c187c5911a1f12759c48f01a13ac623884a490a3214c42844ad895a137a757c703042e0d52756c3ff0e560e32755c49b01a93aa610e8604823b13cc08e851083d70d5c18481eb07460c8211bc247046e0d520fdc5ab0be907e623a81f903f600ba383c6f70e0d) (ReplayFast.packedGroup 6 0x64423180bea26f03c40835135833202fa899c81308ca3da2898c63305061abc332512f89ca12f2892d1250f1944b603184810322056c895c0bf1d82029a894c6250cee1942893c0570105441e88380a6a24b1e047b451238f061ddc756512184ba0984109911f87f60b3288ec5fd0c35446e14f804d0175446614780baa22f3d1482e51158f3a1e12889c269015144463118262a21f07742dd41e383c6042a886c19d10e944168828ec8a21712140ce80c29ed7126c7b5510986ca0caa883cf45087544163c687810151440e31891018c5e1b4287fc6f3066143f6078816110b143ee0fe82010bd20cb287cc44f054a17c434b50f788ca20a287ac6310c5e42a2879c2c904c543c62de843aa1b3109486c50ef84460212876c2830cc943ae2fc878b0101435e24290d68bd717ac80e50e986d20cb2873c52b0a5a4012872c63305060972871c2650151438629a86d0a1bf218441d85caa1bb058483950db84d23b848108f92a1b305dc264888683cb07947c950d7833a02fa86ac6330cc9434e1448664a1a30a3c05b50c3885a111481290c308f1433e2648106a19b0a0c12486af05fd432e144909f83ae091484f50c98bba3f1a863c63305064252862c78d0f0202aa861c5310baa42a2860c6f5065942fe14c8f10a17b1ccc33150bb8efe02b285cc3ff0e561d9a7a0c5db1e8142de2e58855104542d62388664a16721943f550b1a00a1c94857c6af0ccd17e624385f8a15b1e9c23550ab8b7a1992854c4d109b21b42853c51b0281429628a854ca147204c850c465014d079601f845d1f12079421d509f8092177c100509d8d5e177c3324efb87f640120a4c1490a6a14dc77d8260a1371bb43a95099825212fc0835097902a1dca84ac6af0bba1992849c4c9087141fe83f9090a0db010c836509181e2423e0b2813ca11b1cbc1c6412386aa047c091802ea1173afc05f50898f4e1e4405f508782020202842c6f109b5420e82e86450aa14206421905ca0ff3f7482e507d8d9617ba83dc5fd08a93bae222902509a21bc42e886d0892f125c775507980d600ba83bc4e908a93efe078851b014241dc15280c10f1a1e8c00c9057039e3efa83bc25d04be073c1b9876d0f4a050283ad051087541ce078813ca0e3117421c506f907a1532836c6511e2a4172835c2811e2117e602b8eee83b307642fc506990962182833c4dd08a5419628a8828a0c7125403882a501a941861528f2291631fe4458505f88d2153a2f6c5d90bda1b4282ec4c9087d416e00981f0a0b305dc05550578a3641160788140a03317c43ad867e9fa700cc0534fc9892617f434b4fa58a4221d27c7c057017d3e361388f929edb09c47a345f98ba617e42dd41e383c61da27b3c05701813d5e238825c9e9712542ffc07101a908862ff82209e8f00ec0544f1b848a0262455c2af1d9122960ce8859001602fa451c625055e1a1244fc49500e2033a44ec06b085e3e3a44ac8490e7d22361b9888b89363f22444c1d51045221e04f8f46910b028c7a5488382b23f4a43fc09f1ecd1dbe01f876e823b1c1408e487580763e323f2c6db0fc9216e212904490b3028c7ab470989223c6a2fbc6fb0bed17d637d85f48873109421c443d884a10f221fc425087d10ee212843a86fb0c2c1be44df8dfa137a256c6fd09591bde37b870889c31bf4270475d8df21d72229c42708a504ee051813a8283028c0a0413f814604fa228c42708a1113e213844e827b028c09e40c38142030a190c3090641031605080c4817f028405f444d884e1132053c09f014d02ae04f80aa815b027c056485389363e92412c4992031201e2498f6c8f77201c3dd47f9900e1fe23eac8070fa9200644a88248f7f22543df47ff90021ffa3e5c8010f951eae40087aa8f3f20043cf479590021e523f8c89f0fe1006644f80188f87227c3e1482190a6208241ac8531069207e429881e83ab21fc0ea485590fe216a40ec87f1039212e45288828ed722943b54849914a228a41dc8a510b11f5e45287d68f7322ac3dc47fd90961ff23b6c88d0ed9205e44688168fdb22743f64769913a1da241cc89d10e920ae44e88488d6b222c35a482791121ad2412c8850d69208e44386b48b6321542d8452590761492410c8390a4912ce41584b288d7209423547f1904611aa3f7c82708d51fb6410846a866f1fc419b47eb8fde0cda3dfc7ed066d1ef63f5833683ab1ef40ea47b98f7207523ddc7bf03a91dae3dd81d480331dac00c476d8eda00623b4c76900313b2624080a11d913d962168f649e4f1c047934597885a165a22dc42f08b5115621784548ebf1c043af47678e021d9a3b0c7010ec112f621884bc8ecb1c043b240fb862e03ea196c31106593aa63818ea88c0b1c0c30241eb8dca07aa22bc42f08ad16ee21985ba888310b42204447885a111a222c42d088913ce38284f29faf123c7eb4f2585123c92789c42d1e25415625f8564a0a701c424a8edc9f1b027c7c64f2384fa3c8a828c80b0ee9413e11f8200a05b14ac8164f8f80923e3a79fc4911e7d4136237856490f7212c43d504b84fa07fa824c5d10bc21b42823c1e102090b0624d82c0a08b00fc13b85c70edd410e3928260a07b019c81e50418b7a088c81fc5f10c3540f60348354a077189434250399e2a194281bc04701691df6400877ca06b1374094850a813b)) (q (ReplayFast.packedGroup 6 0xbcc727841d081a26b293fc12f250149de2af8510a4eb1d2c3a386ed0dd649d493f92771cc205ac9425287833a3e3a942ccf7007204a494087750f02029c6a487790f6a1dcc75f92851cc2036c073841d1b56393c20681c7143e06440bf8de8a50b117474880db01ce169c2448dab1c9e128c2fc92838d4e3a9a940c0390446021c040845d00aa3a442d3848908b21834251527f8dda1b9c08ec6bd023949f60ba80a6a4f739840538d4924f60c7c78b8e24a4f72514082817f01e237a293cc17504e602b293bc4411cf949d637686e70d7a024c08ec5a70a1212942458489023916162c284050ec949ce0c180ba8b2f17b42cb439f87520ebc1cf8ac095132a241cd8a0507222822938c03b006a31d21cdca89072a0e6c5414dfb80ae47d40424a89940e2a041d28a889a4b37ec6924a8da4e22a5c5438391151949c69388a89073a2a0a938c397074e2a0243cc8790d31045e08d8117005d401613082c7200949be01c8082a4db00fc0544f6180ae3d84060526b96ca015c5824dfb84e237ea452cebd1d7e121445252698e0a1bfc286526780ae018c63b5107807e441a932c31503ba40b2931c1d70092080a714c7030e021a7268dc6f5065d34366868d1a9bf737ec71482731be537ee13682691bf534966878d2504ce345a930c40107fa3e5a92fc4d7205903160318481018928366878a0f141a49763238a109a1f09c4135826f1a1d0d6e36d835a8feb1fd4450525b807e3d4421c52598e061c04349525780ae021292ac4770176007c1304d0d84ea34323b7c4250edd494e078910ba216494675d8858a49f10bc8d6870900e203aa845c05721161dfa926c1a31fad492e13886a10ca549260c68590a48f05dc91092459e0a1532921c063089d490606d80b4a2eb05648ba517b855e45ea91fc4770296098a91ec03f23ed48ee04a80970426458291ccf030aa546460239190a46f123c252523583060a5405c523388ca21f27b8cf71015948c6031844ca45f1cec2a850918a364242916c28f245718cc1305229908615423ffc7ff108d489e3d58846a44b1e1c3c980a9000202fa911c15300520982910c03b23ed487e02e844ca43b059c90dc03f014d420e212803f099205dc053877f0f061e143f6880d1e06420a8bbc12f02b203c408387971d7e3af48bb42538036008c296817f08f2054c12980ba8e470e0c0a947218e421c8c23c521980d6201a90bc6391e454856038849501a1484e035845709fa0252908c68b0ec10e360a1838ca41f18b4333471f8e3e1d8a906c0e7017147562448441204a181c00d84588faf1ab425147cf8142067429091d5017d09ee116827b0fae1f3a905c2770151482600080a6a0d341a42fa52078aca15ac28987330fda21a43294291809a0a42347c68f0b1e10143b05205861a0062901c1e9064208b43f3c7d30fcd480623b8664a3ff14b42b251fd88ee15928fdc0351d59440e26784d7220547e601991f782e2029a8fad08b0ee5186637f8618a20319ac3328721220147ce3b68782a3e3177477951ef832202fa3e5c7cb10e547b602e91238066448a8f5c4990b2147a628d87f0a3cf06d417151e585c2030c8f1cebf0fb1478624291df8332030a8d9c42f2365477675f80c2a3b73afc8dd51d98a6606c27c5c5bd1f15475e3168698a3ab1e544144f4f8072120422e8f8f1e9e10ea879c63921e5474e0068084a0eb117401c9074a3a31c9480251cd84d647328e7c5dd1e25473631291c122cd3bd677a81f0a3971df404251c9804a097283acee10b8e41d28e3c00b010147162d986d0a2fb14c48be51c38a6214bc8c251c190e21fba8dfc53108f146f602285c7087d46ee0318481017d455e3b89156a3730d3c0d851b78afa46d626e8456a367124c7e651b1855e030a8d7c47104c1469e8d38438a35b01ac8cd516f808e45ba777c4871ddd46ae0bf80b4a353132484991a790863b721adc35b0ded469609a900ca347203c409879d0efa467e8cf8106a327010c02e845d232546862b385650dda1c84368519f8016020a8cec071233710bc384519981e2454a8cbc72b07ff0ffc3b0519580ae010c8c9cead20a2424e0219092a323038c8c7c299016d463631e90a8a31706642ce9142a31314dc29a9184a30f16f40fa51858baa179c36851839e0611aa8c0c78d10d63b4a8bfcedd226a1e54423517d8c7a11e28bdc191090e030c8bcc68310f61e4a8bbc05708c545d601a80571d5a1dd43b987a31d7e118a8b9c1911f1d45c62f2820281fb03f40fa516f81c63b7a8b6c04f22d71354812516981020c6411181fca2cf171c76951658b42158a8b1c46501593b4e3128ed281bb019406e5161826a04cc1aa50c38c66430a8afc51b22a6167475e906ea2bb120c3f64f1f9e3e10e23cfc79f108d456e01480ed04060c640824127824e4036161900c9dbb167485240dd81ba3b727e2c2a51f8a071a8acd0470101455e450873c8ff3064c29088848d6b1fe435a5155867606b28a9c1930a4204f2823d0470ed1448e0b49122a2a3440c23c5123a246029a8a7c51b032204f47e781c8a113146c0c8908902794536012820284671fa43e68232a29718dc24b514987120e2c3b051478d32181c34e49518fca25428a2c18d017d450e89a9141839244fe3da8790a27b1774220513b9d7e44d289cc07506a944d6242913488c7) (ReplayFast.packedGroup 6 0x111c72f869b890e0abc132819923ca1a841478e608d2b1a6c2388694a66b13ac2c852178576485a999c3610ded422e377832a8ecb100c3b247118e221d727e9d08b1fa54cc62438684a41700fc9058f4523793ad675a81f4a65f47cc054532d80be01843df532b87ee106a7abc4811ead4ca63c48784a64f1ddc04053258e9a199a464c8c9005d48ee200923aa647039495f532185ce4c7e78580aa843b087416652cba59615f298ec3d508394c6e0619319a3c60b8a191c19102b6030c3c687810f46029c002813a84830124191824103f94c5e170835d05c549ce1459272a62b099c7fe531383064bca988c17f01754c3e01e91128e4714b4391530d8e961b4297ec52709164bf27c3c52d03023e1a985c07f038d4c262d39236a01b0d54806837f04b54c1e114826905cd4c161c1814c80b7016402d530380b20202980c071005d4bfe0b480a6a5fb168c2ca48838bf20abc97d416382c60644206812f11054a1e2429286845b13a411652fba3c60b8297cc28b01714bce02692f29107220c0e3913f1f1d4bde06d8f16a5eb013414d80b68d3b11d434e52f18b4e4bc2979c29b01753b360b68ecca5e3036c91b52ef86de0932976c6230d054bae01b92e984523ed249bc12f126d4b9e1a7824c86530d9c19452e58c721a72971c49120ed1a1634280c0a5c301ac04b52df8712096a96ec12903994b6e02b8f8f0f163ab296cc475005d036614080d8a5af017c0ca80bea3eb47d404152d580ae47ea969c01b1fd91a163c9887b0d094b4623f928aa59f1224966c06b08b14b2e4268795017d4b2624484a4a58f096c0148152a58b1ddc8fd52c38a36064409f52c180ca3aca95fc047016d4af60aa92bb8052096a95ccf0d01554ade0bf9036a56b0d9419452b380e2201a958c29d0c664a42957c5e90bae1b42956c73b0c4a3dc2955c20b0b5617da954c1991bf54a9e0cb8f8e870f0e0c12f40ff8a6e0e1c07f52a5886203e429a814f08f2063423d80bea52b120494a52a38d5a129a226c7830eee1dfc40a805d08fe020c81a844ca1f30a247fb4f5780c63afc40a90f90181036606c82b9016e006c00f8f5701a142c612e8261056e42c2950c2a101710a460738290888f16942235213808e039424492131fc1423e28d908ea06305cc2ce851520614a7e023929d851602da94dc16f01594a6601f8438a52f135422051b78a2a20ac75f859d226a066402a91b6a52b205475f8063246202fc26e9248a527169c251529183ae0e0c130528f89124a362d384a4a517017422752898b461292942c271015141560ab9054a5031aec26d527f8c0e129a93dc1712143153c8508846a4ef13a422a85a50fa6182c2515245a48a02b220acf49014d08ee20a823b060949d60b89261a48a02aa89cd261036141ee0399138a02310140aa4fdf82fe47fa7e0c09306de04da7b2c489091613ca563c0572245288624486ec943707347998f6894330c7c1338a04942f149c248858e936712347ef49ab80ba1174041405b80b61fa24d4c47f0899251611f81fe92773f6c15147d389d21422376c6b309450bee17d841c8bff056c90d431b80e2125422b422d892641ea08ec36d083503fe7e0815281c7169c3a386e70e961bac37686ef01c603fc116831b0239111e24584a4863733dc0948e61063635244a2803302de02b43bf87850f6a111c293852d1d4637a445281931b56071c20680e11c9d111e67b844701d6157e3598620888f35240198e61128a05bc05687850f6a1e0c3bb87870fbe03842478e4f081a071c0c68447010e020c114805500ba389406a8e9103fe10bc80844478c42110434f8e7d1ffa117415285ff1d210c6e67b80351cc205ac06d80e71b56393c20e840d063602c40bf80af03fe37a42238e2522ea45dc73e831f086e2b1a18dc5650a4e14b475181ab1bd2064c4f6422d8e661b9c3a586eb0dda1d1c37780e301fe047411680e51a9108b604784471cfa39844a2822d01be36aa116ce6102ea010c05687870ffa1f7c05286210d3e03a4727840d0772288417140ff8e961d1c73086ef0dda1bac2af816b01fe28644d58a1b025e33dc7b28e7d086e285a07fc74b0e8e3984377855f02d603fc07186eb0dce1b4c18f831b1c4a07fc49d8cf7025e26944d986f7130a225c4d687d3081a08b4727820905d226a24c2c2f7083924ee93d8e608abf1bb42af450d832204ea07fc0e30e961d1c73086ef0dda1bac37392751a9203fc18f927f1c4903fe4c2893b01fe49dc286527f850e07fa93dc31f24c6389293ac6ed0e8e1bbc3a58e6102ea14342afc55f0dce14424a2c26504e607fc71240e38e961d1c37786ed0dd61b9c93a80e3128a49ec0239277016949ee0718cf7088239f401a8e6102d604bc94087750f02022493d49458e8e352437692750dce49dc37687470dde1d2c730927502ea1b9c37580e30a1b24d44a281011295038e73087330a1a33dc04884471cfa038c6a481751a9200fc05387870ffa1f7c1118e6101d2037c7278dab04da10341dc82df14430dcc15282af1f523a9a071ce6101c6393c20e816b081a49dc4d68a1502022882286ce61088239f4212803924fe1dd43b9878101121e8c097927d1a9205ac942855f016202bc0bf8de9014603c48cc81051d460c7c712850d040a13a40e78e9100ba1da2942ce6113560c7c712804d0176))) (q (q (ReplayFast.packedGroup 6 0xe4404880f10263afc3ce8f030efa466472e816d233e3b7472f848b088e472c2d2933701b6398c2ad8e2aa333204c3be88091d7e005c72a8ff91b06015c8fd913508ba397c72c9157891610bc129919a9ff305fc296848f01b6490405c801d00423fe40a9513782b246627f6c54f0fda19142d6871322ad3f3672f919d1cb13b0e097895f82b244da2adc5f91b05005e2ad804f002e3b9471547ef8912129a269cf570ee5005e4af855b009e4d2473093571e2640946fe85bd0bc21744135822909a6398c00b848f1106360a00bd3491cc200dc1148017180a30048c644b7810200340f840178c4a09ac6028c010a2612dc36885310a6e3b4c72f8dc310da21c424180a30f8a1fbc00b81f089a7156c0279025097e3c4c2e885e1180a300424686a71d86128c06d84d292bf156c02793491cc23014600869f0d42398c24684a709463c4c81280db0bc2174425f84d39b06015c2698e5d0aaa12dc36885310a6e397c6e1815f22fd15562168fa289a710b426985551f99156e9a48e611a4e3fb44af8e2b0d42398c2ad935892bf3fb434f92e91cb212244af8d2701c24d6e6c1916ba52605427f6c95f22d63fb4974924f1cb13fb60708fed1b0545ae9748e590912349c9a48e6126b6360c9af82771bfa01448b58150a6bf397c9ad8d8300ae349c019935d815244ec3bf535b9a4e00cc9a48e6112be038471592850f0e21c413892e91cb212246028c0126ae4acc6fe82a31cc608a47878ed3054a16f4765844104ba41de23b918ca033124427490772032164a974d2e91c5601744af8d2701c2360c7f68e5f26ab449489a52e980ba4d247308d2700664a143c1877726ae4ba46fe518d885a11e47ec918c92bf349c4af8e5926aa4d666fe93578bca40729aacee91cc611fc02e93491cc21894019827701521e1c3bf88711d7e4d54253869f0d66194471585bd1de208a478784451b060a9400d8eb2a6ab123c2458d83226a397a4afcd272692122425386b323aa38ac9aa92710c1a181c80e8dfd054608a44af5355891212949a9c4f508a94d4627a8456a69f109c28a847d0fd94d362de8440a697039c85f5349885a301460085dd0d5a4a5c2208f131cba12fc87a8d270cca198c1328733213605dc82c87210f0a122c7818e5f268f14542a853458bba11129a1c7210ea54d06319825ca67f12148db533b89aa44f2878c4891dfd3fb669380bd091605442d1933a9d5b3ab406d8d829d5b04bc01c80572682397c89a878f0eee0204756822308ba039c72c8e2b09121f3c878933f09ba37f422b804d1fd94d0602b8039268220244098ebf0efa3ab48e580e71cc617e47155341a682039c715534180ae04bc01c90f11bfa122c02680bb26820204756822308ba396499e8fed23354d060ab80570eea1dcc3d18ebf08c617e46e18e6302fe472c8498e5ca1e3015c01c822901021dcc75f85f9226a398c72f91cb21e142360a5908c9deb3bd421d5143850248323e7c057259639743e784891c561acc94947cfa68244d43c788170f2621ec9658e5d090a450c8b68e552462396424492930d3e12242178425090a1f5c3538e611cc6189415786830f9e17c46e1825308b148c622e9230a67f10bc99f845908aa006c03884dd1b0612149a084a30fae1a9c7308e630c4a4b2c72e916b04a639546e184250f9d4b2e0cc84850b3a14549655341890a166c2d38e5d0a2a0664965533f8c0e17f494984a3094e398c72e859b01b6120c6c18199236e1ebc766533d8b4a41dc30384a2a66f039c252415180ae397405291f90efe3afc89a8e5f266e398c2438f8f031a06446e185330b4a16548a4818b02a14cee25185a300f2129499cc6b301d54cde353901ea39711741168e58a1e308a401c8057010a1dd43b9880b1d7e3c042fc8e611cc618b435191cb04ca43c28e5c0390452015c042877510163c0473087731d7e17e4731862d0f023e4c693828f21e343c4332515da396204a843c6b30955401628a915c941b1aac761455b8ab639740bb8a0d0ab639742468277007a10b405687870f061e1443887c90eee3c0c99c848d0d4e128c2cd854d097e409400d804b100e334472c822900ba421c0fb4a0d8c7e156c3aa8e5d014a077c16782a30b7a1a9c0bb818b1419156e0b4848d266e334411480a503be18fc16782a304ee00f421680ad0f0e1f2480285bd0d4e128c220855b0aba2832802c1f1039e3e8c31c852d0a56401412e5337807a3f1c02590250b7a49c488987870f0a21c47818ed31cc64cdc26a8e5ca66f012c81284bf02e23b7499b8e5ea6733b4c73185131f454cde7e3804b204a1bc42168c051802111c26891ad01be452c72c8d83225a370a938c27104d239842f58dfca287349c8a191350f1a1e040b48d27243639547a684431bfa49c48f2c2690159450e0318e59085e12240cc848502d23da43bf8ebf114a030c6e182af0a5a3e8c7314edf8332450a34dc0e5008e3b7c04d869b01293b7e07280471dbe479495f8e5f02523004602804701ca40dc91d8d8302ae015489a918b0f1a39743d1817f2332370a8f2c0e5008e025c11191e4a57f0394223469b80aa3004602804701ca48ec6c18ee91cc64afc1328223049238ac157869b1dde397c3c9848b0fbe129c34f82e0a3cb38ac6008c05008e03948f28d83247701947eb923b258147967748e63257e) (ReplayFast.packedGroup 6 0x122c9494017980239546fe801719a2370c4a88e59235a397c90c8e6300d6122422c869b1a4e00ec30692931cba38ac5ff80df1b0530066e189511cb2005c668806b0912115c27691ad1cbe4864731869b1a4e00ec6028c011c56360c06f92c1234a026a715c69b1a4e120c6e18ff91c560abc054877f1d7e477a72ac01719a2370c4a88e592432398c8d68e5f090601ac34d8d2700763fe47158049048a025c06f80a91b061dfc0cc82af23b9370e7fc8e2b0d36349c00b8cd104ca09c41348e61213e37f24a8c69b1a4e005c668895102d200ec06f8d8300c612047fc8e2b015a1dfc75f8ebd102a3bbc06080bf226a118c73182a5031a397c6e1848d0d4e18e434b85a50a6617c4833859092a33fe4715801719a21a6c6938951044609146fe8bff1cba169c77492370956398c6c1869f055e3c3a5ffc69b1a4e3fe4715826917fe395482c817709921e0c3c2880d1e0646f473086ad088e12ac72f859b21492ffe7fc8e2b002e334434d8d271f8e43247a68ee90b7a398472e8e630d4218940bb887e92a33fe4715801719a21a6c693816912a2395486493571e9a49c4151818b1285254634d8d27002e334404d803b02d23fe47158bff24361dfc3c18ebf0f3620344a88e5d0b4e3ba425292371cc611ec7788d8292a304a429d84c920ba062c086894b128214140f489509ff3005c668869b1a4e03a435982490956026c7fc8e55007e169c2d285071cba397c31081710b7a13248408edca06f3d1482c4ff981d2092404d86b30956012c28190249f9b458404c4ed780963b62756c48908ad1a6e00b869b19a1283e14793228923124423c47cf81ca40da384d1bd1dae1fc22c0c48f2545156e8108086802f3ab400b415180ae44d200bc55b1a4e005c72a8a0f04ca414c92d85811cc200e40548ff90b8a1e14781878710e21dfc0a886250e121f3c9498d831cba1d547e6924b132e03847155053802e39542ad8d270072283c13280a91ff21e14781870908ba10dc72c84890f9e4a4c6c18e5d00e205c476e919b1cbd3fe62c08e61002e39542ad8d270072283c13280a90f0620343c3887108ca05443128709013e10943b78655087e117472c848925261f3c72e8d830a7e01c4414919b1ff1283e2c08e610e12156c693905302d2435475692930eaa062c92e8a0ea1ab156c69380171caa1dbc86a845d09123962829cead20a616f486ac709002e39542ad8d2700723da43c1880d2526417472e50538b0239842ad8d2704ee37f41388e2b0e1208fc0ff86211fdb1ba48744ead802e39542ad8d27091e12246c18e5900ae117489145818e12156c693858104ca44cc75645818e12005c72a855b1a4e00e40548783101a16047564fbb9d66034c17f830100da0fdc11b4ead802e395401c86330cca199c2de86eb0876117472c842f09124a4c9a145819d5a37f400b8e550072156c69380a90efe20ac75f87870fbe1c240a8809f084a18cc1418e2b21b608a42fc8e591b0610bc244807108f2128c22b85130b3613742c08e5f09061fb42bd866f0cf60b82756c2890bbe1c2486a454f8a2a153a601c0e120a51c26356869f02a2005c72a855b1a4e027c01c842517fe300c73086251d5a02a43c3877f08ca21c443d8ebf0d6619443298e2b0b8a16fc2fc8d83091e3eec22e8e59085e01c438484591cbe17c4241867f10521c6428a851d11431dc4450873e9f770544730855b1a4e005c72a80391d5a02a43bf8ebf0c4a1a7c3598e2b0bf2360c3c388710ca2171432987851e06496c7e68fbb1cb93f3600b8e550ab6349c04f842517fe300c0b884c10a7e150c7f6848308fe3f327ddce610ab6349c00b8e5500723ab4054877f02a2189404f84251f76144c29387ed1ff3120c72f4fbb8ab6349c00b8e551cc23ab492d84bf02a200e405486250d3e1e1c43886530e662202756c55b1a4e09c43598e2a82a3398c35381508d0b10c47dd41519cc6123400b8e550ab6349c01c84250c724a4c72e8151247a05c46c1877f0f060b2440a87770d2e17c434292b3110e396425f805d2516020c228847d0252137472f85a50a151f3e2ad916b1a4d1a16246855b1a4e005c72a845d1cb24acc9ad455b802e39547fc845d1cb2156c2cd85a70b4a397472f84c902da3b7442387b71d9a06340cc8d8301b6227a2adc0171caa3fe422e8e590912156c21284a3094a1f5c34f86a70d66036c7568e611cc649dc7158d8304ca02c431284870bf20abc72f80a100ae481c342879103321f3c72e857323331ed47664ff99ff2005c72a80390b4e169472e8e5f099205b48d34ff98ab63fe400b8e55233248dc6c19175232a370c0bf8e5ca333156c7fc9199246e360a8ccc0171caa45d48ca8dc323fe39727fcc0171caa036c7568d83016245d48ca8dc31cba14b4796455b825e005c72a8039097e156c6e180f122ee05646c1810701b61e5c75e9137088e397a2adc0171caa156c8cc8ff91b06015c8cf84890916396472f845d226a472e3c591faa33f05fc29684bf002e395401c85a709ae159c21c80171caa11749498e590d5a10bc3908750a333156c25f80171caa39740b6909308ba396424491991b06036c91b807126a1466600b8e5508ba3964244842f00ae45fc72f84470a66472c2d284e901ce11e473184a30b1e38ac31182af090e1a7c3ad86848ab712fc09780171caa)) (q (ReplayFast.packedGroup 6 0x3af4406843f097e2e543a6830715e640b44404b95897e0c3c18581410a2622025c9c5bd0e9a2fdc585841b02b6175c2f4830715e640b457e8eff070a10c4853441b807e2e4c0ad841b014e064c3c18bcb101a168c2938f39087d2c2e2de874d007e370c25f9133087d07ce3a685bd03e62eda4e9c5a70acd07ce1868309007e109404f89d3172a056c20d80a72102441c0c687871fae1f24585807d03e52a0650385bd019a2f8c5fb8f492582281e8ef8a071ff22a02503ca0717892a0601f9291014e1e0c3cd8ba1083606347eb8e5f1639281e921830b061209a498787870f923964952932f02e2281c1e783db1501281e1858309140a0f24503532f963a4b0e06f8580a487477c0668be29ec71bcc7b150e18a6e43827a4d2c31e92490a961c5df1725274e6e184bf13a5469e2de8bdd234e2ede2ef8bb6a58316f40668be317ee2f169588ff917894ab61308efb04b94aa6014814c97c73fe45f152a58c6619a24e9c16913a548c623b8668a2ef09b472a93290151033635780cd03ca45dc5b686330cca16f48d385df16c545de35780cd03ca18cc99291768c33008401681fc88370c3c185803f02b6105409d432b8cf643da180c6f30655091e3818618819b18cc15c825d004a1abc07080cd05fe0c041fb82472462106a94fc169220d2fe60b7817117f14a460b8815b174149f60b0813a81bb123c06e52438bbe2f12918c6330572199c12f83c5060146a62de87330cd545de7fc8b789deb011477a515f84f24ab2231c15908c542260af9088829311dc0a4507f808641fa8a7c15f229d0e7e24292a887370e7c1cd510d8a424432897c15f22bd228e35088a29ef3027c7bc4e638086398a72fc0351cbd396601b8e58a2271204918510f82be4b0a87cc6d70ded1f4e2d287d2a1e300cc94d509d806a45da149c293213916c621585b08f770c343dd41d5861a07523dcc30d0f711dae186876a896710a4259505d808641723f2c3090fc9438e0748a0c87db0fb438850d58902490a82bc285252140e6072929e9a3714bc8974c3d82ca415a5e0d0390875069e24c81a695fb18cc87c450d809e409219ac63b221d0cce1b38d1a83b318d40ec427b88e2199a0f2c50d051a18cc83381e515fa3fe401f842501420c3c1868be3163a2f0402b90d518361db4635878f0d4609ea0f2c50d051a18cc16786af264a2bf4286838f0c7e3fe401f842501420c3c1868b1d00ae1da43b6877f0ee620243c78f9303ca306c13dc0570912128c2d291351879079601f8333066a11740f2827b0109429e1838b9315e64aba57ec50d051a18cc57e90678e9a30d6356866697ef00fc8d44bc19ff200fc21280a1061e0c3403184810ed24b043bf82a52226438a57ecff924fa143414686331ff200fc212806309024b041528387225a2e82286d32f17ee143401f842501420c3c18690a7186a419c132828901522f043bf842f0ed2015c57e852d21e1419e319932f254a02f483385df1e4a43e4779866907f61d1c166833d046a4cde19681fea0cf30d49528bf7007e1094050830f061a4cdc054877f0ed2015c59a4c35a14e419c61a533784da09cc5db532fa54a2fdc7fc803f084a0284187830d17c609b4054877f0ed2018c02b8c1b20ce2c72974c06b18014b06050830f061a1db43c780c0a54b0a0c9524bc1807e1094050830f061a2c5c5e0805704e64cba952cbf7254a4b0485386af0a1a18cc84e86650b7a469c5c98bc10a5a4592960cff9084a028458e805702ea4202952c283214e1abc5fb86330cca42742de91a720ce2f028d3c03f04e6469c054527da0ce306a853d0a717ed438e7928bc4823b0fd408e50a7884a00fc050830f061a018c3b4877f24f92fde9528bdd214e015c5fb8b10a14f00fc21280a1061e0c343b490a70efe438a5fbc06317ed429e01f842501420c3c1868769214e1dfc63591131de64ace2ef8bbaa54b18cc7fc8bf90a1a2e5c57a803f084a02841878307061a0a0c35786650cce1bac2e787410da24acc58880570eda42043c7815725494ace7fc8bf90d5e49da5fbd06717ed49de2d3927181d212aa77bc48b1ded1436187830b02c2486c3bf8ebd0a19274e01f830f0612274c90d521d8f4e1e1490d50679ff2122490e923b17c605a47b487870efe1ff475f8e5517f218cc14691ad187a12140cc88a50186419c5d0525d89124a8a91dc0e917fd487635691ff89124a4a8f9c3f50599477e319874d0cd147763508682a353444c13491a78f0e1f24829519f848a026a8b5c5150af9459e31286490d053b6e0748edaa2cb10bc87850a781420c3c18690a6a22f19ec2bf50d581420c3c18680570bf21db43c750a78eda1e3c777509f82ce427a76cc0e91db130060248c009cab09b472a4f4982ce48747a4909ea14b0aec1c3509f861e0c2c8535081861e0c3401f91f324353cee79d8692a0cf0a941c34ff9807e0c3c184922109923fe282ac03f222e4882829c30d061200f40fa4ff982ee274e4e987829edf4a6482a921a9de310944434ecf899246f2731c30f061213240854e61809e02ea72fc30f0612397609781049cb30c341848f6e9cab0c2c184816f081a0eda715c26b22cd37f629391649b8714b40c085689b0705b48d44d2784fe0dfc15b825a99a3037c91d4c058b3a14549234c0181d23b3a5ffc6b1094d254630984a68d37) (q (ReplayFast.packedGroup 6 0x28cc6654a9b86c632e2519c27f1a4e08dc17f43db891e0384132827716122c143598fba83d707ac0b48363007e02b43c1880d1e0232e20f5c363007e099413b8279160e2c0c6558c850d6605a405391070f0e1dfc324864d10f63afc54d8a3315de0f3c12f8639196e121c96b8a3315de2ad41ed83d705620acc5678ad903d60d5c7684a9b854a0aec65b8625090e1a0c76480c10be232bc02a876f89121162374c5a70951191e21985b708f113c62d284aa86c74ec457986b3007e02a43c187770ede16f413e8bbb048f16f411f827d03fe0c440eb9217048e186c3108a9b0dd20da43239337153a349c1b183c905fa098415a84710c7618f41aa8ea90da213c422b53bb8b3612aa9dcc2bb1f2d2bce9d8823f04ca00fc0b48af2a7634ec49dbc48f276b03849d9c6b3094d4ec6359885b158e448c8d1805d1aca47fc6b1504b94660f6c5774fbb85723eea443c12f010e221c5404af3a20e029c2de878303fe1ddc3cd8af29e13072479980a687e70c6482543bf83ae096c1f9929f0b7a07fc1df8f08a24b1204031912501814ebe189831504c53d1682c8f4520b94eb62e38650a75712143f653a988ca3e4a9afd35f0f0d4e9e012801f012911ae23593a59e0615428fac05723e94e8e13b82791abd4e8623784a6a73f09f417f4ccd8a2a33329cec52725294e6e2de8f80a2bf43840aa417b82f6457a9ccd3970dd618829cbc6210c3e16cc2f75061a0c23d9a9cac46d0951174e2f185d30da14e4e2b18f3d89ae3cf25cbc03f0ac6159c25f8157172d4e4637c86fb0cfd4e3e29681810acd42ee20381cc9d8f019406f8ec688b7116c6104ffb84c63ef47fd416182c22bd485d455b8452156c98752d1a5560fb4340522f86320eda444c1710a9f16742a7488784461ee618c81fe8dc7132428a922e861b0c3444445cb88ba3e22106c05d007e027c212816101e2441c05388870dc61dfc40a876925a208342d787b910ae172a20ac15b082a4e229c6c67f0ade15e40e4462b886e043228fc62b0a3e1fb29c5c52d02a94e260ad9152a70f06e4171457b8cde15ea9c2c4b509e53c3678692848a47148c450482181e603c4410538384d2383a9c0c63d04b94dfe2de876e9d8f0124763537d8b8e41fe28d907e95eb120c57a537b8e1a187a913d21f244e424232bcf750cad4de626e818d22d5487e28d84c9243d1c0638287010b254dde39984bf0ad54dd624a845887cb0f9412783e0a6e71bcc19653718dfe143a9b7cf150ca94db63129004a6d7167481881731e613f460c98fd1226d4da6312847f0fd9474e312847f0fe13bd601c8f010b8e09ac11488131dea1df48e9488d831a22328d1c039025e424c264816d23451ffe3ff83bc904320844135367a12613240b69239a472203a9b2c4e50da14d8e0e282e6827f063409f53618c4a194a7bfc04d050e3dfa86fc5ab21be17d2972c49b0e021c0c16492e4978318943508bc0920b1cec4824f1b80923c6a9afc8710cad4d6e1fb83d5082d4d661d387e4978301142e3826b17814d26188831504054d0e3118652a65f04641aa4ffd84de3ff2959c19325654ca61428f9ea58305ac7e5506385c6063483152b382ba3f2a22dc49508b54a9618f83b6a523057c01c812f01e2433a809c26f2025405e24c81a3202e0552839c15920e53cbe3758f2f0bdd497e01c82290b8e09ac92ac12f226e1ea43d287c9096f1ddc25b52438026042a90fc15f0a99473621291cca3bf20f4818517783ae45da8d3d34f20df14542ce816d099241ba11ac5a10a4e060c2b24207846a081a458c8b107d91f2e02285c71c561f2c0f8517787060a1412d50ef8f4644da3d0c12f226e056407887a0a1db13242a650a790e2195281bc86d0eee1f140f8800d1f693fe60c985210af93ece051852110521eac89b4f399e720b9a7bbd0310e763dda7a4c28b070605f492a8fb301753ce643587da9cab05b42648edc95eb028c57a43e387060f8a5fcc5c704d6194241fc1730b3a40c441f8fca97ef1a0c41c886897c72f742b2874b20592f762b3925f0ad52f2e0b781ca978b01940248f729777015487792d2976f11dc333445b8e061c14038845a972f02b47a28438972b40dc8494b938c6643b25bcc70308b52dae14b9324962305c476e4b0b88fe487a57ac5210fd92bce18c8a81825e47ec0058104877714840c9813e83e70c5c189815283cb12ac283809a819b07945c580cd04ca00fc054878703e60a343fe83ba83e703341468a8102de07ca540c28317b9175e319866287770eec14485d687770334132803f01521e1c3e48e5915024b0c58841f3819a099401f80a90f0e1ff418583090c660a0c5ee83bb0e66469c3568662819b03340f281f316d60c3c184803f15022db47fc8b790e9a2bcc5af815b014e1dfc3c18ebd0f362e540854af383ca07cc0668b6b15022db47fc8b790e9a2c2c9524a81807e45da20dc0ad26520eda0f9c03f03e6106c5408169014e1e1c3fe8af29503106c54081f3091e00fc0b480a70f0e1ff472a803f014e1dfc75e830f060e0c2c57a86330cd21d043a3868508f2144c2968141172d2a060f9841b17f22a02579c5bd17ee39549594a81807e029c3c387fd1caa005a503c5a50b29175e72a8bba883703345f641f3891e033401f8a070b7a2a043a681f317ee2c2c20d85e90bae2e4c053877f0f06) (ReplayFast.packedGroup 6 0x50f607292b69123169c29684d50ac61104375842d25261c84448543b8d6649daa1ccf1301d550de21784890e421f5c3a850a584fe4292a1ac04b012950ce39d8016a70709c49c14ff7850a3fdaa18c27904da393aa17cd491a421a846a54f0782ee3c1c82c542d807a02a2a15c3c304c150a634884030ec1509e13482711c2d37b66f68e7ca84b0fec130533788020b32851c03f266e02b26f6c27704e237b268ec03f214610fa688ce7d1a3a09ac68852fba5f603028c5c16d2315508e031917e84a710bc0bf852d0b4e12f423c8253234216dc22c542181be4c22a0fcb1102e245fc4238001283b11948fb541b81e244ba371c1790dc55066147920e892314cc2178490a02718943509012a5131a8498d514d89164a2285bc1a30b29417e05b801f255928360738a0c8e2712fc58844a98d4a12a22d6c5ad0c8a1c4c85b444d897e1132544c033015928760be92f2942706448dd47e781561e1c3c288711e06417c32a471b86421f9c118439b95120e6c38d8a130726285238dc3a30732287208dc1190236033a25dc0d10802033a1bcc049229a0262090c71b06f103ee25d812101f5505e18a831304fa096a8b8c051047e45c29bac07126e950563d1813ca823177ca0854138bbe07faa08c31506223c6414f911b015e081230fc5fd0c3d4c0618a8317085e4c02a07c623275d503618f8a54a81708a47c445e580a217941025409862a0c4c8794b3f967a064459f54078bba198aa02c2652455500e146922b862a0c4c9155401818e098a9ffc40d11814ff61d28a62a7f7103447c53f9850e06da4eac17d03e506de1a28343062a0c4c12d82610c720b320d9c1b7037606cc51241b793aa06dc4d6499186260c444c4c98313120e744c851e3a3c63ff2916c315062648b29fbc4690aa14fd6216804f1ee507d62e391bd020207d29c5c313062e4e2a9cfc041273d4fce7888f1d052a06229dcc04720f1476618a831327712cfe0c68313062e2cf459f819902aa14cc5a741f386860d1c1898317029a47640f951dba3b61dfa7a9cf53164d4fc618a8313050648aa9ccc27d273145c618a831122e14fbe0aa814d0a5a062a9ccc23d27314fb675c8654a0f30c5418b842f20f14fae0bf93dea02f14cc80b53e980ca4efa7a9c18d1ea54f9e0c093dea7cb0a8405d53e381e242229f0c4c912554f7e29681f2999b333466553dd84f219529edc81d1045349e13f8d26897b139c25e4325864a178c0ff53d99e0a154a292c7f30a491a3e31e868ea15b148485683baa7af12fc28644bd81f212f29eac4710b4213943475337a66e1e0a8f5c533034647aa68dc0f91a354f4e3998552a12b44f487a9094a7a30e0c1ef518784e643c43c1879b0f0e1f2401b812f063e4ec4009918708814f3e00e8d1aa79b37f468d87449f4b064c7d251fba04247ea9e5c45d23d925ae29981a3029d0ca64b58329127116c60e985b0a2c7458c4395051a0a247ea9e4c27f070d4f1e14a817d24194f161c1818aa78705e439d85529a4f14b40c08d26a7831bbc198484d88ca21327fccff9226d4efe216804b1ee53fe67fc87ab10994ef60258cd0a2c3458404a53b1808205ac18f8104a73f0c7c0fa4eb582ea0c7c75a80aca73b11c479142b9857243929ccc0490e454dfe2418fb2a66f203421f530d8a06026a96fc3290135250e0c38942a58f3ca41ef527d81e249f294fc74d271d46d68b082230135459e312887e8e8b1d1498650cb84fe0972847c5271f2128461d38a10a0974cfc677503fa3b2054a7b7cb070b461dfc4048f6e897b133c25e501b890e47d27ddc2b725bd3ab60358eac8a0f141c2af4305a19635920f5c1eb226216f494f41eb83d6092435980e9060a12ac04d803f01521e0c406843b0b7a141c3104a1b891246d2182c6b3049203a413283050136101c255859b025205a450d4d2787064b1a563c38302a907ae08e8fbb158e3da4693877f1d7e1acc8ff8a3319c207ac6774ac7958e3eee08e8c91224601748d18d951b3a3b6e35991fe9a4f43646744bbb8b4e12aa591d04325592c2624484a2960f122c2d1939c9607026c579c4ab00d32654034850720512bbe14186668cd70a5c335874922012ad624585a50fad2a762cd87d6953716f481f4a338916407a4cbc5a51e7d0bfe2d1901a857b0644847423b836e07048fa41eb833246ea08ec23b03d6092407486b30956026c08e82650a0e4dfc2af411d85fe04741824247857a091a11dc1eb01d208ec13f896e932b1c0c37f861e8e470c4418a81fc882712640d180ce847709940f58723047a012407486b31db63b64182823b0956026c0fe806900ce104c18883550a0e1c0c30f472383d603a431f84350d66092404d84ab0dd2141c9cc46e9932a192c4cb4247857e0d520f5c1eb048e038411f86b305724e7a324c1810e450f6e764867721a90d8e0c88874848f0d8c12343bf8b4e26ca123c1eb047e1acc01f827d02d202b43c1880d087616f4969824686c70d8c0f582650d6608fc1df82fc86c70f6c0b481eb047e1acc13c826506c6441c2de86490c9a07fc86c904b19950f6e0f5823f0d66485c1528363007e05a405391070f0e1dfc43d8ebf07b6324c76491ff19c50f6e2de929308f640fc8b341eb83d60d8c01f83db15363c044098465015a05bc0b8848f01c20ae4759802500da1acc3748b23163e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc72380871c6a2fbc5f98d7901d6015c286918b097e393484e848b045d148672380871c6a2fbc5f9804b1f8e039406f90251a4235e425f9221283e1dfc7268ebf09164c9c71f8a13045f51846e040c5810e38d411780c5010e45b471a4491810e3d3471a43b58916128a117cf4d19890316062807901d604f62479292818b021c71a916d1a4205a406286a71ca103160438e3509aa11042de916d1a42110c6fa869f0bba393c312827710fd021e5f78bf3084a08bc72380c5198a021c6bc83b51a4204f422e8e3f0b4e122458486ad0d4e094c7278e511b821894243909d1f6612fc7268dfd046a1b9c3e9413d818a33140438d79027a45d46e0413d818a3314097813d018a33141178e47010e35e402191f5203612147288e4d0d4e1a6a09ec3b51a4208bc72380871af20314662804317de2fcca3581990ee639342458b0704a638fa043c087045e4bc472340c5818a39341178e47010e03948a640c5818a055c3e78086818b08bc72380c51b8250f404340c581e2148406284910279031604387a70f221e9407880a3045e391c021842501ca484c0c98e3f08fa50842d38d791d62129425580c500c61234152876d1ca2073c35682631c9e0dcc31290ac892321640c68fd71af108be11784911c9a0ed469080e5008e14545f78bf319a2484c72a859d1af238fc41e80a1033212148d38ebf105615fc062867b1dd23942117ccc5092239341da8d210992010c212816d1caa360c097883d1082117475f879b1c7e041c2448011045e036c0a88d78845f4a8c774822f1c9d124604392bf092233148d1848b10723afc22e8e3f0b4a46748cd822d0fae2c246bc80551ca2393c34f8625090e451480c44918f2e202484992bf198a4a4422e8dc11c7e122c29985a509d208b4347849088233d2400b43b5814a021a117d36d1ca107d613b90a2810f021c7238d21045e4362043cd2102d2010c0fa8cc5279604bc1178e3f014e441c89187830b7a002c02b87770f3639746bc8087092a07a46fa8887076a467472643b584ca10bc20a8dc10a5a169c8ff8b9708f21a7c32c87330c463dc472741f59a420ed472681690086029c3bf8ebf1d7a44dc6e094211af207d489a80631c7d0ed6690822f235a38fc29394211ede35e2117c6891c9a08bc7238527076a1042117c6891c9a34840b48043099208bc662845d025e47e471f90550f06493c971919b156a16f43cd880d09e2006c0128e4f021a46f43068319040637d2117c4c91c9a1694245809f17e22fb403c91ad1c7e2ad472785931b8214cc9268d790902018c910905521061dfc2de85c50b8e16fc28b85191d7e20546fa8771109646ec76492d7048a1f34417818d032e137c2c884530be2083c30e87bd045e13dc27f81311381164e021912d1af23f5c763818d26fa37d21dac6891c9a34840218593076a3702344cd210d12391c39ec4c918091a2669080430b26370407884148b27348429684110a5a05a40218bef17e650846bc80a70efe3afc2d381f51c7e46ec764818d03320a944d98e4d1ca22ad424592fd0b22393c94984e50c4a1a7c7c39149002e0554a1880291ee23fec39984d71bf907d62d3804302d2029c3c287b50f0620343bf8ebf0f0e21ec3e4852d013e10945f78bf3085e122403591ad097a4b3c58484791c9a17c42db86890d3e188c89a8199090a4684728867f0fda00340c0856f002e072431981291c9e50c478d81f51be910466908169013e010c2128cc508ba04bc71f80a70b4e4a3c217848913662c243c3877f0f0a03ac92784791ca21a7c43d87b526ea393431185f109064e343f643b5a35a38fc89694211af10ece0148154863b10b48df8eea80b712fc3c387c917e22fb422090250b7a01446fa805b002603f202dc7830f361dfc72e831d08222014401880100b610ac0e9876885970b2c75543af8a6e14d482443ad851e393a1d4c5910b2614c4a1443a5874a0ea41da83af15950ea61d28a9707662a0a1d2c3a9075a0e94543437b8e2e1cf43fa837a87630d9484543a187620e84560546f891e128a561c38b1ff50e8e1c983ab07462b0aa36c33d069e04daa35c12f224d51a6025911d80d60262254c48d0951228e353911c8f4300d43d04555890e228a1f7c48d0aa904861f78120864b090c19244bd8a6a12f2852d3e927793efe31c90a482cb05947df41e38082078a823c041208d456e00e915aa34311dc8d054678e4e11e2a32c6b301d213c2376c48b0b4a1bb297fc03300ae44d43c6878125fd518e0749086a5b7066496d44c7898e437aa30c5332319517e971860b0fa5517689a878d1f4e395299ec0f102ca442a993c489267949fe24480db24fe4dd275bc22900664c3c75b8783001a4c9a98cc72f0da1482698c88aaa36f46dc965877f241146668cc8790a8b73afc5095459890a028475f87ed001e44d2a2bc62509064772a2ac42726d1514e1478668a86f126ca1b51c18c4a47047695451853e1992a27c0e5094d51360728ee8a8971a4c79d901489a71174269544981b64a8aa23c2872645511627a831aa497189492553f79f8e012c2de90250caa12fc9fb537b88e2198a7e4c45d1ead091e40385fd1f9201cc176937b048d510e2689024a883013c77254379ed618e41648025004e11e4069908d1f2d1b9e3739436a363121c8d84fff9ffe1e42a1fc0e11d65) (ReplayFast.packedGroup 6 0xc443ea8977013625cc4be897512fe258445f835d0e260e4437d820b02421fdc3e8932d0f7e08c477781e903ce07843c6897b003217bc089804b204a13e44bc47d586260c5c07287d5236222ac0c6815503222e6a3eac78d0f022f64a168b5a8cbb0d0c19c841e86c301e404686a70092299c391865d133e0d8236dc973072225d21b0c1df068a0d0c16686c90d7e0ce418983110c2210643a883610db629745508aa715622acc1ac86e111351b6e18983110faa0d744d08aa515562afc55e83910db61f924d0c35d06260c444d08abb15522a8c10583970dc21c6a4d0c31306224d6400b8397153d1f5652d8a5f26b229821b0c36105a628ec5fe82af16dd0d861a186c90ec20c4c18887d515d22b345758ad515ca29d41b086d511370e743f2c20b0e351f563f287d515c619f463647d584120c4c18887d515922b441ac86e1073a1c6a3eac6d51e7e1f5444d93328fcb0c4c1888a6514d229c4539839d0fc9267e0468049050a1c8a046c6a718da016c34f860d011a122422c805504462e340fcc2af090e4bea046c69f0d4e183430986ad011a09141a28343059a0d1c03b831506260c5c0db81f904c502465ad8f93166d02361a18345059a0ce418a8317049a267c048808d25b24eba4cfc345067209349678fc706861b243b08223059a267c636897b13422c4c2e38b6514c62f0a589cb7514c630224d0cb8314c630b24cfcbeb17722f7c5f485c712f7267c4bd867d1341299e024934893eb2ef41148b1293e716f44c3439586260c444f9839527f927ce189831113e60e444fa4a6380c6120415792fa94770c4c1888a6706260c441cb83a714c5262e942942d007e2efa4c3c04d26911a264c38391131516362c68405024a1d8c36384f28bcf179c34445878b0e405251cc03f1ea210fa36cc6d90e0d28d651a8a390a8628ea4b7c16902da056468346e98dd225ba3cbcebf0f2d29f601d8fe294f305dc0fa499388ba264a4fcc079026d152681881db0436096a2a2c5450a92151c2a189f88a8b29e453e8545140140fea138d3f04d6344a818c1db25b209822a4c54913f53abe3108eaf0c2d406e373841e833b06749134f6f86ce04da4a5cf6f13f5085610a894aa03311d43344fe382ee488488a810c897312e426d469d88da1a727b7ca030aee27a279fc361041208c2791c02904c529de0cc8e34933314b42b1421582ae266410a454994ee152453e4efd8b4e413275dd03f0299267623a802d04c526662a485471331266e13c873b0fcd252e10a894d0a86252a10ac953133615144ce4211842a0842758c213018e4cda755c36f1f82024c9734e51a52a1dca727c1990b3a46640a84d8388ba360a726c62520d9391ea0e88469c7f46342864e359caa05b442387b7039137d60b6917e9b834d3c321854e9af312243eb4cc58a6241225f9c45d160d2fc602b92ca97df028475f87ed017e144c9244bed807e4d725cbc48525b52b1e2938f6e8e3f3cec38f4ac18a5a1e9a54bd1f902e23f8a543c04701ae02da50bc19923610846108802e93831c9c3af41f58b8e07d2452c4c9248d221e35284a290b3084c166459780a2075c791827d270218ec2f685970da21bd4102449b89363bf2402d27f1e2506be2d0852709d2466c79f8a1700e606ba0fbc63304bd07be01b8080800f07dc00381ee90071cbc95647f59bc206646ab47cd8d961b1429c47c1a74a21ba3d3c42f091211e2389c3e707d225d2373c34906760932344c42d238645421e4c3c90cd114862428171236d124699f877f23f10ffe0ad88a50efe17fa1d6c51528aa477a062d0fd1d764a1a043c5331e7d016e0438e3500b60eb4690803b1e9a391c8fb87851e06391c0438e3500b6012c1d68d210a4240943898e4c80b7016c00b83ad1a4203140438e35198a111c72683ff1c8e135422191871be9016e02d8e47018a4534726805b1c8e124402d8e47075a34840628cc51ed21dfc75f8151261235e202dc0871c6a016c727868921923312344c0c507fe111c72643ff875a34848fc87851e061ed43bf8ebf018a021c71a859d1622054476684bf1af2063424780cf0337006c812405b875a34841c781690076027c06280871c6a0ffc25f84cb09861a24662812f23f21e143da8f03204a111c0288e4d1bea16742a782771d9a073439a819b00b51a260438e350cb3012c81243ff87fe14847264593831a2b1a290c0c5088d0ffe1d68c051a410eb606280871c6a45b42238e470a1a393425f83ad283637021d6c0871c6a45b472380c5088e393478985bd0a1a12fc78e81571e2209940278bef17e605f400b8f171bea010418f83ad025204bc66293bd012a026c6bc8055044607dc89d87c0875b010418f810d0f36210481883ac845f416c08340c5818a1484662812f006a391c0b680871c6a08bc06d8d21013e48843bf87830f0a3af43bb879b1e060ffc81280511bea164c6e080f1226e39348ce8e3f084e01748ac4593810e38d40628e470a42331401a812f045e036c69092210f061e6c3c28f0307fe409400d801d08821ed4247842d17de2fcc2c98e4d0b3a3b340c680d5075e11e412b81548b27123c2d28533034651bc23c859501aa1c9ca1443ff891e05b40438e35085a2fbc5f984bf09a2136476e810712be39340768dc10b4a14cc8a581a308f216540aa872707fd08be0628521198a)) (q (ReplayFast.packedGroup 6 0xc444a28b37007e03245e385c704ee25c405480e10efe2dec75f8150819300fc244817123f214542ce84910f0a42843da8f030e661cec76e8437083203245b780e112e11066189831107be101c0e58b8d031a038444f436180b6031436686bf0c7e0d8413e85ee86c3016c13e826500b60d8407082f305d2106404683450d9a186c8ec8604889b2bdc5a08b49167a171c59f8f4e88330794046848911464a4c20c940f171a11342e38bd8889b00fc054878710e2119404f842514721954626853f18da10863128487105110662128af716822d2c59e8b570b8e2cfc0508625090e3e3c3c6886b10161c221b0c1e500b60d8420c8b37073b0e7408e441995ee2d045a485c713250e7622e8c3686c302343f741e586c2016c9f881e486c34e6402d41e5818a1afc02d80e9011a09240f2939683cf018c9aa40c580b603140259025011a03a425582492619031602d8307011a03148b88361062a49ac183808d062a2d940468169014e1dfc75f913514662f32062cb3703ce016c183839d02d20d1c1a18419036210841a3805b073a0d0c18384190362023418983170b36128c23d846f02aa03148fc859d0efe2dfc5d38ebf22e50316046805b0b36128c1ce8347062e0c4c1a18307083206c423781550bca30fc5bd80c51745108601e8421025e11322f2c08d0d9e0d1c2d3929309aa3d94285444d9e1211340cc819316f64e2c5b0444d96fe30fc0c8938b174d10868fc877f1d7e317c0a88b8c8833122c046901e873b023418a43958b7a001a1b0c033007a2c1218ac0e11dd90c1ea208b5a841b4f5c84e41ff845a2d5a0dbc48f0243036c253408d811a0994359820d02422fa40db8bb904ee09d45a18361002d06de359820d011a099418a8311060e2f7c1ca81ff040a091430681b6872b1acc106830717be023413283150622184c30381fd009206de0268b0d168606dc9ba93cb17c10c1e0468265062a0c442f2420d811a09949158307041a1acc0468265072a09ac1378b41177a0d860db86b3011a099436486bf06860ce4189831106c10e56183820d0d66023413286c90d7e0d0c19c831306222f4c5a98267002e06dc1b0c0db0172060c3a7841f07bd0c1e106808d04e209a4a028bd2841b0234132922b060e077c359808d04ca0c441b0827104da2cb400b86a726ae06dc6318e7d072a07fc2de860720aa4dd46218c2d27ce11741068baa872b4d5c73e808d04ca1acc0db860d26ea4f2c6164361860e1acc0468265062a0d1c18883610446184c3068615040a00c4026805115ee2d1c0db93751692017422e83950872424c25f8b4b2612169c7e08510872b457457b4361811a099418a831103fa01345ad4307811a099402482450e450486a02808c8193032413b8279177903265a0827516890236359808c812314f4a2a408d8d5a319c02d808d0d4e1a7c364834306721d84048841f0192128463681210f0e3d1a090c62510e204849f48ec7182a2fe45ec412190e2492c39987df0c4a027c1a2833906260c4459b80331f1a1dfc2d38c4d02f6005c1ef8285060e093445d896312d20b9c80288b102410326048805b011a1a9c34f8c6d0c4a032459b93e91d8e30545ec898b1d722fe2064c05b0d4e31b431283390686107c046869f00663e347bd87870efe21c443d882b1da616f40648c3726ea0c6c2f884dd00e21ccc2478343068e0c4c188919d18be120ca2b82a5275e035423b818d035a08c4626856327ce13e400b812f081a2742118c59d22d503263c18777006601e402e80c9182a40741838fb4819300cc22e844d24b502465ad808d01b6123c1a1834701220a2c7a480b70036033c059c447035902461a2808d00b608c419c80db1e2e093436686bf01223c442f780b3019227d45de8bf50b8e2962064c3390d7e1b241a1831306221d4420c8a8c81670c445968bd3002e08a4a064091811a036c78b809100b602341188017068a0ce4126830706860ce41898311072a10642104091811a0ce406d8f17091e0d0c04880270166034c1288479083203241a2808d00b608c419c824d01b60d841ce89f512c90e7604680db13210d860648345011a016c1188339049a005c51d8307966e08a45ec40c98d921afc2ac875681671a9c046805b01b63c5c04883450d9a02cc980860504620ce412686c90d7e0d0c064935b0ec21d4418383611476005a1b0c31306220b4c36d89f4860f0c1c4c889f4860f0c4c1888a5d14d229bc5328a7514e619f41ce8bfc812302cc06d86cd0d7e4fd40488f728463036c36686bf27d2019454380471ee60a1c048c5ef11962f6463385c71829023602d808d0121044e7c98eb91da502365c686a7068a1b3430286ad0c0e17c40468343059a044c9dc8a671f8e319c353869f062a0c4c1188b5717ae304c4c585c70f0e21c4888865084630abc24386250d0621dc3c0886b13162d047158b4682272cdc35386ad011a1a7c636805703f208a408941e786720d1c09b41138bf21e343c0886b1f262f64633862516b63f9c4c3409182261a9c5c68091055e31b2048c08d166e1ab4353869f03ce0b8411482310bf21e343c0886b18ce2f6476989f3012108c63538c6c83cf1f6475f85f918d9044e046834506861a9c166831506260d8432e86ad04c62e3423b83430d921d841a282cd18da0abc05092cf00f21b3435f83070626) (ReplayFast.packedGroup 6 0x594465c40d002d059645a805b120a02cc23a8423005a0084217828b1e9249cc05b826101b60dcc5b28b471196117465c8ca719da3254022848102c9232e7098e871196375a5b2ccf716923a748ca8daa968f24140598021085e2d1c6728cb91e020a2c7a48809016e329c75f80db142632525a3cb471dea02ca5b0ce1308ba32e25a4ce9108ba33da5a3c905016610cc5ec8bdb1972468c70d8183168b169c537490582761f3c99188b5263a016c07293fe916b008477240b38042009c05988b51db2016a45ac0b326461f3c07282cf263a2304206813ba072005a059c42d004204ec6c780db248202cc0be8017116a016c20e93fe916b10b409d8d8f01b611b49d940b3885a04ec6c780db19b6009c23684bb019e04bc45a811b016504ee217842d1cda336c02e8481006a04bc4828dcd02b2284c0c880f1213a1e343c88969211212fc04487a30f6a39e473982351cba04ec0e38391002d2416216812f006a10bc736805d168a05f40bf80171ce6462c73c8447156a039c0588e7d0eaa016c1378904968b10b42178e6d090201742398021005602d40a780e7031a016c7c7878f0eee02041148fad1c1123de23a802d0042097413082ed078e07f21c9c39311f20e64486439387260e4447b4b43837606e448d4b0d88ea2c325a0c2cf002e10742068920967f05ac00b42db85b623c259ec4750bbe5142596c6650cce410c7a04b1f802607b258ccb951d0d27ce2ef89f2879311d4016802107920812465c5c7119529d653a89f2962726cc6a54a119d8217e2504c33f1ea928165028a1114112c36016826095ff00ac575c14f07960552574c383051a488a441c62d091a220a05fc47d00c6066405f8ae3a27e3f2a20bc16b082d2b56264851515a348a482e4ac98dfe142232bc01704da016a0a9cf2302a515462868f13097e16f432b855080031a8413881f9055e000478642c7858e18e4131825d06fe0a8a55fc5d705451ba61b786e88483075c1428240882f05a40b68d2287ef14cc24c90b687eb0fdc1fa80d285e30dac1788416957b149c2b343378dfa0cdc41a84e29577519c908471b8dca07a438d4ab380523e5a3cbca130f2e257a14ac29526450fa601e927886bb45f47f4423387d208241ae8232956318b4351869295571444285870b26c92aa674683ff1bad2a9e1e58262954b17e4157848722f12a8e206816f26412a863829370953f11bc25242bb8576432a0d7d19d035d1ba610986e8950f0a343334a77807e4a1253ac8bf255d180e30192cc889b12fc2264a739d7e18943f6800f1ddd29c635684aa94df2f745f184cf0e8929a6319828d2649299e319828d20cd1156382870308a929969428ec11ddd298e824929694c309a475b4a5f867e0cec0d84a5d82fe036c0d5437186de0dc42874a5ba85602ea52cc6ad1342198a51dc45d11f527d61e3826093e7268414e901893a3177c33149c988ea42ba4d0c7430e921a124cfc229006e1e2a4c9c7211f3926468ab81ae93171324212854d107a21043f6880d0c4642ac82e49878b4a3bda4bfc48b276525f60bf914292f718949bf4979897e4d324bbc2711da621a44398ebf08ca3bbc000928492eb15fc152875b0d311f5613582290fa925ce591866692e3122c23c4969a4a24a1a4b1c205048643024b0d4150f19257630692d282cb018c0b2494584ba097c0ee83852151232e61e8fdd20b922fe31e83851fed22ee245852f08f11c2635685db0e12199a458c6ef065916b636e85ac914712ec0d6489b86760b32441c6a50d3120a614793408fcb14f492544d389a6495a3c5c05724ae1e2c77747d58d42220a3e8c101000d1d5e00d93508e471ac425147138d620c52384c7430da11b6e05093aa87d70c241f58ed10db5048e20081228dd3100499746db8dc20e9c19046cf879e4742366c6b30fdd1afe0c192a08a7f00740a744918e664282226c5bd1471106622e81ea873b11749454361825e03c48a74317853242d20f2c0e7094d032602d808d062a0794064805b06860d1c18b848b091206c49f88c2d1706314c22e819903d625740738b52862f0794064805b011a4a4c18b93f1185a464c6214317811a4a4c9f88b8318860c5c5a984911466314a18bc0e70fdd079606481e500b64fc459641ffa67e1dfa064c0c900b6039c0f2808d0fde07fc50684ab094e0c542cd848b062e11746128b770b4e30740978a76862f02342558b1916622bec59386250142169c8d38b1e83ff016c06480e7011a1afc31f86c90956169c3a78281011a1ba2064c1e500b60d84064811d15ee00e418b839d0876202475f81ff0a7e0c6a0ffcb3d167e015c0a880bf169e121c0ff439d862216f42e3894516810c5e02d80c9023a079457b836106222d2418b8b3d167e11347a785bd12890c5e24793b500b503260f2805b011a032420c839d16320c5401f8343068e0c4c18b8afb225a018c57f8ebb02ae486c3bf8ebf226a3d4c8dd465d88ca47e22f2d1af2525106657b845d1691032604680c923fe106229fc08d23fe2d2c26e84e9169e2fc46018b3c88332d2c0f28af706c218fc062808d0d921afc19c86cf068e04dc26d812f099227244ee874f0c96277a064c08d146644cc04691ff06c2016c18880c9187e10644a28ecf179910662de905c819302348ff80c90b7a417462640c9811a47fc1b081e500b6))) (q (q (ReplayFast.packedGroup 6 0x3daa1edc42d085e39b423a846d0d4e3d5a1ebc42d016605a469842e9885a050c174828d1cf90ba621682e919b6059402d8c19182a00841eb8cd11b1d0f5e350842d016634c42178e6d02860994010806303f225dc45582230b7a1e347c08781261e3822174c42d085e39b402e91fb085a02cc69882651f25059613f814388da050c34f864b05d2192c01080271db2059217bcebf102a0f6a0b2c0270c9650fc0b281430d3e134c00b826508da128c17b83d703d50bde236869f094610b417b43d788ba169464a8cf30727018c5f642f799b6363c30c805d0efe3afc2d291351cf10ba617484a6858300cc7b041658c96050c34f846d072602cc32581430d3e10cc013846d085e32040b28cff01c250fc06782c1272a3aa42c283d71a95059617b85ef09a610b40598d3108ba00e432581430d3e11d423686f30ee6449c0b281b905d246ec3c7881721aa17c434b8d4b0cee2422379c69f016611d42368ebf102a3d5c1ed8d4a85ef192c0a1869f08da0bdc25345ef885a02cc69885ef09a5192e0a184d3002e02cc216805b083a192c698840d0de617bc64046f381661034460869f01be33fc05fc0b308da128c2cd92931466350c6a38173017d192e0a1841d00b61a7c00b80b308da10340b788dd2526062a30cd0f124da336a2b8c5a51365059634f846d094d050e269801704ca02cc0a1805b02ca1acc467898505e60ba4074892111e6242c30c864b0ae23202325c4d304ca49b43bf8ebf00b6106459c8b35192a120496b82328c3302cc2168d311b1e336c878877f1d7e46ec0a881bd1cf21694497414389a6005c13280b3085a0084167841d028634c45ad8b5d081a2d0448b845d190233443538cff1a960abc904414382862d022b8c45d1251050e167841d002e09942168143081a05bc46089170ae2363c98f842d05c60abc3538e7e8ae310b40b7840d004e11b406f8cdb21e21e1c3c287df0f6a0b9c171807f1f89050e167841d002e050c206891682871a9c132926d0f0e1f7c00b840d05c60a945518223059e10740b788dd1182134c22e87850f6a1dfc04f80b308ea00b42b88cf901be36b40c5818500c6098c0a1914926aa4bf47524571859e107400b840d1182128448d82a511ba02cc23a802d0042009c157861901d6026435682630252062c0c28dab038e050c8a494550ae24bf46d34619816611d4016802708da035413181430309134e00b8265016610b4013846d085e34ec736816f007e02b43c3877f0f0a1f7c75f87b509a60f4402d841d081a2d0455188c105c60a9448b86a71d260abc6cc80df01aa33940c6930a87a3059435983d082cb03840b288ce89a7099421780b31a7610b4736803f002e05bc056877f1d7e11cc01583f900b6107420684d31b32186474982af2362241c0c68191049e05546eb461984ca10bc0598d3b085a39b401f801702de02b43bf8ebf07f2107402d840d1182134c075869f0f0a1ed43c387fd0fbe11d4016846d0c3223c416f82a50d2e18241318245157e0dcc80346198042009c11189b30132166c96e44d384ca10bc0598d3b085a39b401f801702de02b43bf8ebf07f2107402d840d11821e143da87870fbe037c67284d3059210bc206869f016634ec0b78475004e11b406a86970d32241c0c6858d05aa3f2c0e388f10b3604a4307850e89a710cc2178e9309a6241c16a867711e2247c10b860489a710bc74986a11d221a7c23a8433054a3aa416f891f045219cc70989250bbe100c793866287f31a7c219802708da10bc1e880e11d66033c16093951d52161474983d7919a19cc46843d1885e11b46cc82eb072703a425342eb885e339451981511d190596013846d05d60be406840b388ea0084059839302ca0f44073841d05424f941eb8c3487a3008405b80b5231e4c721c9c0b3051e02cc23a802d004202ec1c986ad0cce0ec61e782608727008405b80e705b7232c02d4165816611d4010843102ca005c3568b3d05b60c4c1c980b711f23b8c33380e70e4a016c7a0826717b50e4e14780b285b702cc489828f01661ab44908b3d02ca005c23a8021016e23e4333839301ce0ec416d805a82cb02cc23a802105424f940b283c3879e30d20b2c0b305422c32059c475005a008405983d102ca4bcc14d89f503f9059645a80b30786016c269816507f10f4645a80b30786016c269816507a20fe600b826f050e23e21e8c8b501660f0c269816508ea4bcc14d8fb111f23fdc7dc83cf06fe084c49182cd0c96408a1e1c47508e600b4010841d25e60a6c1e883c307ae1864102836b083e0d341a183f90e62178c34240b3916a11d40168021016610741458a5a82070dac80d40b38f1602cc48288b500b6134c0b2842f0206384c65c85ef88ba245a081c0b3086610b413585c711f2247405885ef11ba1bcc378890d020624623c5c8b502ca008405b899f0169134e45a878b1c4a10bc0598905169233dc0b2802100b6134c6d580db248202dc4cfd31d1181134e114899f2506134a3c5c905085e02cc5a4816505222d1c20e891689a700e42178e9108ea11b4269878b1d4d2d1e059842f05364c4c7d88b6482cb059448280b3085e2d1c00b829b143a4c4c7d88b6f19ca329c6768c9501e21204031908896df10bc5b78d991d0e375c264909c96df11748d18ddf22ea36825a3c291081a016a0b2c8b500b6) (ReplayFast.packedGroup 6 0x508c6a34099820200ac05980ff1a8610bc69d8b5d16b6050c1328021004e12fc16b8c81026604a46688cff0132025411182f300b606946858165031a46ec3c68fa703f2169472a8d4683f310bc059802b1a76018c132846d09461a7c0fc8b12834b018c0af851b142645fc3c687931a8e3e9c3ef85a5076a153434f9362826702cc01581331a160b5c64084bf085e34ec5ae8b5b020200846688cff00861e5a099c02b01660b5c64080ff1a8610bc69d8b5d16b6050c239842d005a0084218802708da05940c682f90a0613e4099813509b61ae466884a3094a33fc04980632316351c0d2858f06aa50a4110876085f300ac05982d7190212fc080842f1a762d745ad814308ea00840138cd119fe46ec78d878d1a32202c02291bd087e35242de8a5885af12fc080802b016610bc69d803908ba10e4409877d025e10bc059802b1a760174080845d24dd03fe059802b028603fc1e5843308622d745ad8745085e34ec080847508e611b42d385631e7a1cc43ad82d708ba128c2528c810d3e0be406f89b30fae016c67f8d4b1a92018c157862526610b5e2398143086610c4059802b16ba2d6c3a280ff0b4e158c25f81010086060468583d5085e34ec01082d71902334467f8927122e07143cb42d7808604bc78f895e81ff050c2198431016600ac5ae8b5b0e8a11cc4e9402b828600ac1ed843105ae0ba42178165034213cc07f8021004e11b406f88c7094e025c461844b0c1a23321fccc4d18a233421edc3f902860b5c01582e904ca040493687851e0610cc59d8b3719e60f6c5888ced03022d121edc14300560fe459b8b3b020212fc1ed84c919d90f6e21984310e8a370a015c2d700560f6c06f83f9194d0f6e01580ff05ae040401083db11850fe607f93cb02010f6e5da8bb108ba3344653402b82020994936878307b612fc3c28f030f361dfc75e803f07a20994080926d0f060f6c25f815b0f3600fc0a1802d0042009c01583f909a622e41ea855d118223240e2895e89a70b5c06f810101fe09949368783101a12fc94c845d1472056c16b879b0f0e21c43bf803f013e050c1c7842308da10bc59d8b39166a2cdc94984d701c203c434286ad0d4e016c085870f169233e437285bf26d2148c92543db82b604041ed83f908e63cb40a1847307ba22021fcc0ff05ae0404059818711724f2c06f8cec87b702cc29d81870992237a07fc101085e03fc74384c9085e03fc74381710202099493687851e06050c5888e8d156a3a440fa83da87a3487c4af81bb21210ba60d1816481ff0ba40a18433086210bc61b8c3b0e8a0994080926d0efe3af423a847308da0f442b385a11d1a44dc6eb80ff1e790f4617484bf028610bc61b8c3b05ae0994080926d0f061e6c01f80210302375c4af812f19a23392174c143086610c42178c3718761d14132810124da1dfc75e802b1b86375c89b93cd1d190b5e21782d704ca04041748b1904ca0404174925b097e10bc16b8d99187630dc0a1843308621d146e18dfd15510ba616b82e900b610bc132810124da1e1c438814307a21a9c3568e931d2238ac1edc2851c250f4621782d704ca0404936877f1d7e36641758079105611b42308a33252620647468e87105a2fb42428199283e130402f84e104610ba6132810124da1dfc75f83f907a10b5e0a1827f00b60b5c132810124da1e1c438814308da0a341428dab1ada38ac2e38dad0d4e128c2d390551b410b5e132810124da1dfc75f803f0286018c5f6912d237622ac0c681651bca15c46f5416588e62bfa080c3d7085a04041ed8d8e820305940808433085e0b5c75480c71dd10b5e132814307ae134c3c287b50f0e21c43bf8165031a11d4016802708da50fc068805b154e0f5c21680b31a62027c60c842f1cda3054219842308da236416b859b136629bc3eb8e7f1ce639f43f2936885af238c0e584a105ae239a0b2c101028610b421784730866009c236802b02ca0f2c0aa82e91b1e035475480b31366169c0c344d3885a02cc0558d3085d30f5c1ed416582020f5c21684730866009c236802b085e053c46b8dcd0326064473c8d8f01aa3aa43468a3282030f5c216842f1cda11cc013846d05d205941ed8d8f020237342c288b911ca134c2c680d511ae064c73c85931cfe160c47585950ce6128447345838806160c47181bb037a234c76a88dc8b2710b445c842f1cda134c2c6802720151636472842d085e031c2c688d911d61a7433e8e7e8b0b10b40a183d707b6363c174842f1cda10c41e585850b26112c4ce80c7118e049422384f28b2716140a183cb085a0f5c1ed8d8f08ea00b4a0088cc8b0b10b417483d707b6363c080858502860f542168dcd07ae02cc69882650076061c05687830f36164c25f855d12be2d0c47781c511d9164e2168c19182a10cc01593cc8b0b10b417483d707b6363c0808dcd016634c41328fa51cf104060a1847300562bac132842d016634c40a183d7085e39b401d80ad0f0a3c0c3da877f105610c40c681a3034239e4279847d09a60f640c08e730b3a2c448b581c90202112c48844d391ca112c47043db885e10b47368063090202cc698814308e600ac1428e09007a44b489585931b990ba60a182e904fe016a174c143085a0ba473f83d7016634c42178e6d04ca009c055877f0f061ddc1428e092816336c1ed8d8f01be)) (q (ReplayFast.packedGroup 6 0x56c21844338042122c2d184791fb23e448d04431a18a284a217c06b0926115a216d2a904c5108e075928e824f031c093440384ea005a1afc6d506bd06960b881a487f31c14564435f86be1bdc45483ec87ab3d240d5433986720d0c1ea43e786b21c6a1edc09325dd04ce19e836502650f668de8f1517f10f5e08c850e87ab0324167841e87930f741d843bb8d5a1d521d5c53d0fe10e861fd8afc864f084c37382cc852714a4149422180820882191c63315d10c5601c89aa861f10c445d42f98dea43a2177c3ab07410bae249860285d3123444342d785da3ac2016c2ef00590aee00f90d0848f1aa412342b9806a49520b0c03b02c10ad6187882085271b1c9ea422184e63ad20b2c425210104ce4ca9028823b00d472e41018906147a07fc1591fa102ce21391d2813309ac3e5402d88061a4442c402b87b23fb2013cded1a21008623a842d005a10c40158021004e305460c8e7d01321abc5964099885a02cc0138d31004239f460c8c15005611d40b280fe804f008404c8027085e040408e8cf7169247b208ec6ad020200fc04c8027005611d421984310cca16f408e81330f06203421d845d16762cdc38480fe8267040408e805b08ea00ac33285df0cce00fc98780a917b22f6c4d08656823b040404c802d0266117408e4133859e032423a802b0cca177c33381010132009c59d8cb913420c5400b8c9504e6018c5f68a3319e5047615c81ea8203008401580b308ea00b42188b5b16ba352459680b30266008604c8027085a047466d805d004200cc080846d0d664a4c18a8a331ce6363c73c81710902069208ec02102020264013846d007e047422e86b325260c545198ced192a33cc0b8848100c606960cc912a8043040401580b3085a00b40108d31034a16f42e3904f1a31069621680b31a6202640138c8108ba00e421d81010d66202421680b31a6202640138c8108ba0c5449486f319fd040604c8027016610b40808d31190200e422e805d034a16f4828843a83f309bc00b41a58166040404c805b004e32042168d3120ea34645ae8b5b005600b4010820503f209bc00b8327034907e601580b3004e32042168d3114760262080c05b0132009c015842d0846027c13888bd0202336c07f80331f1a0e3c1eb87870efe21c40fc82210d4e128473f88ff26d21894925853d0e2a1ccc36e873f1ce6229c9c788511b9a05842cf4221813200ac216846d12064a4c51986411ce64d3c73c41f9885a02640138cdb1f1a1e1c438877f04e2027c0158ed31cfe26cc353859b0b4e16944818e731cf21f9c321934e8203009c015805b04e2027c04c803f015204043c3877f0f0a11744388f0301fe07e42de8ed319f226cc35385a70b4a240c6768cf302e237020fcc0270132117459b8b3b085e00ac01680211202171c21b8b6111fa081437a81a5917e1a12080c05b04e200ac47d4099885e10b473680b31a760404936877f1d7e00ac45e809900b6009c35980e105d63662080c09900b610bc0598d3b005611d4219802d08da0404748827904ee005c70986b32766097413082bb20ae23dc9498315054a3aa41b98e931bae25bc47288e71b3219d419141018132016c2178c3b016634ec61b847502020a4c4d08e13028709cc00b4099885e30ec0598d3b186e0b3c07f809904d209c470989f31d21026621780b31a760b3c07f8c3b186e00ac23a84330862026474887091dc5026621780b31a76009c672842d1cda3e4c3c1879b0eee00fc015802d004202642de85c71c26081418c8169025e18ac5404099885e02cc69d802719ca10b47368f930f0e21c451c8ed31d2626cc2d384c91d0d009e01580b308ea00b421780991a76009c02d80ff0286384c134930f117a1dfc75e80df1b3209841b983831bae064493e4165934230d20a1c42f013202cc69d802701fe30ec61b8431028629d47484143885e02642168e6d005602cc69d802700b609c445e80df1b3200b4010846d048a08042de897720aa3a4c74386a72525040601589c881330264013c02700423b6204cc099005611d4216802d04ba098415283730202050c6c780ff09020e0c1918dcc828711d4016802b04ba09841fd837306260a9402d847308da03fc1c2838302861a140b28d5b02b617fc3bf8ebd0776369c2d28a3328523d720b2c03f005644b4882826904e236dc6f485e90791050e01f8b91225a2ed2080c475005600b41308313085a0084013846d2842037c7eb8cd107f2111c2528095031a3064630859b025238d204cc0b300422d745ad8cd119fe00ac23a8473086600b4218825d04c20a941fd837302023b2404c878d070a0e0c3d18d0b221e350c3a280bf8b4e4e4a04cc05b016600845ae8b5b19a233fc00b809904de02fc099c6ad1a910406010802701d20ad48b040ff8cae026602d802b002e10749fd402b813204cc059802b01fe350c2ce8d47020210bc69d8143071e108c264816d1166237c1ee83d907aa0f2c0c3892d121e246448a813905d214f437081bd07ce33fc8dd837b09021e343f8880b0c8a4172099c099020200ac05980ff1a8604cc6a385a527c104ce099802b016603fc6a1842f1a762d745ad81010042059467f8cd11b0632020b2c02b016603fc6a1842f1a76018c8c541338132040401580b301fe350c2178d3b099205b409788c51256320406f85a519fe) (q (ReplayFast.packedGroup 6 0x1d24963866893a338ac7af91b082bf03c4021851b02be210c82e907f03763c824e4c633051e1c7c33385bd0e6648e421f49c18d42404c15788730fc23ff2408c73b0b8e46f44e0881108d2429a4e0d229237926be0b9859d135d1d163508744935f06645718a168817102c6c843e3851a0f8a4d5c31f02ea04124d0c271147107460e88f6c88173a0c942877f1d7e1e1c43d87df1836102c74140a984e20744054499f9d8246c20e8c78703a21dfa4cec26d201e02aa4c9c2af0c4a2fdc9b043a19e4a0e8410e440b983e00047424379848a0de2113c40b044e0b7a43cc73326c10f6631c88791f510ede01e91e486ef476c05543759f9e3b320e9c83d162107463ef887b1d7e0002095c04907b1011607881590b8e0c7c9cf93b1076e07440e9813102560ddc1ba804487b3091488e43458c4a0f6203bc347068a01dc34649918b7a0cd24c4c0ed06320472491c425124617e24c2c159221526062128923142d245e4c089168db7121448446458efe1e1436d8f030c8a4d1a484c033121126062aa8579236125ce19e82cc92e309ac68c496186364de47a540ff825e03fa4a2cfd5224120fe0cc883e925f018c476492d80c637d2495c51502e216749304405880a062a494c40d26d50846108824c845f00dc0b6812f1dba211442087c90f3608ba493c12f14c124963bb812f03dd1a4e18f8e0c87e317f424986390d25017e3f893b0800309c43508625055e121c4bb80011dde155445591b1262e1a0c10592ab00be0fc485949238f2a108245dc03f04e24d7c942462f8c5e18c445d4921890e45ca410c74d052e2dac5db88208f3f057c876879f25211bd60b8923d1e0a1bd248fc03f24f51ca64e0875f0e5211e248ec41d05b62b7a351d15f00521a8a022c7bd008a0c7c07888ef02151d9685c876503ed216631989d08d8f0e8442c452f88de512a236c5310a5d10ce1ac846c86d3149c219413386d204ca351c6c70d45180e23b860282cb027c0b246e78c7a1b9a48dd26915551c262e787089233010c1e84917814229ca1f5d3af1289094e244825284670b4c119435786ae0faa382d19d13211a8e3608ac2884302842104597a82e165a2c2c6a30c5a1612344cf2b07f61a52218c1691a15101682b818687232a2c542839115210e9e202843087471c145bc439793121a241cb83a713010e6620284010d310bbe1d18a8d05de2b2c1cc8ad28747101c1d18a8c922b05b44214913892618b435185fd2895244618f8016921f0cd4870490d9be2242e13680168c3f3efc00b423783fe47da039c80700e641ec11b870d0c3d242602b81a49147228c067490794be4caa482c0b113d9240e2068bca8deb132437a90549087417442190ec9203132456848ff828637bc1368df891f70c7c0ba88fa91fb012ca2146e7851a1b9a38dc6630e661c6a0b3c51b02ce491247dcb1f021510f62de843c8deb46a42a945699e56214a198c3310dea1d1c2b448f9947e02c44ad48f785424c9245ac28f2232007c45a48f380764a6a226c663089a158a478c5bd21791fde11382d30f7e1c5e1db83bd0fee1c5c1be48ef898a133442548ed80764d72475c3190779136e36386b909b5239e8c4847891cb1a2c3a948e3990a099c64448e184f2005a46fc70b0c41087e10f860491bb0a949ce48d99e563fc21c3c633070d1a4e79d84310d250e1e146838691af461422048d39afe3efc6aa48d1803e4092165c4050595233e4b091ba8dfb1bf422948cd84fe062a464c73327b1231e18f81750009231678193d30cc5230e84b8b0a918342446e648bda78a0552297c52f20923f1a45dd0a92279051e0a3802e865321641668fa11efe0cf49b9428185020ca245cc773062918d631a8a6e916b18cc992858c916718dc23c4641a31e007c14c86408c57018c31548a9851e18cc15d8972914f144c23c4887883a0b6c4c648858c72415a191c52d03020c8a440c52d0d2120cea2d88688beb12fc23944ad899e135c7ea420f841e12b441985f490a3107416d8ad69053149c24c84789043440c2b148138e9a060c55e427f84fe0e0c95e4803956605523ffcf491abd11ce020826708e51fc6009939e8fcf40046bf47e5831a222a3e5c73b009e143422284bf0b7a40ac9e1479799063d24644478b8e763e6a3bec383002d1d8613a847382d611ca3a2c8ab055e478a398cf4919951c862de871f8c663be238dc1730ffe153a37bc37325491bce05191e88dcf0e14130435d8d1614e2010c02106b91b860108aba8dbb00844c9469d804225c2091c021024508460108210822f008408b449b8042126a34bc02117891a460108fa28d1b00847b9468b80421c82342c021242119f6010917c892f008424b467580423bfa332c0210d1511e60108478805f0084017464b9ef602443bf4643a56a4b7a320c633216118ae92890d68c3310047a182cc8c07200c13045ef90821e6c00245e9851650da2c9c2bb1051163631989728b0b1c7c5584583a752211a28fc5110a3e143a2aec63304c50d9637a8365065d148e7a68d88836b290c5258437148906ce0d981bd037206d44d7451f8de23fca270cead259e3f1c32c860909f251a2269c51b110911d61458f1088e70c7c921939e821b00e421f41098c4a1a845524005821a0014084446d8dca480a10fc0210432087c017443180424054a33876282b7) (ReplayFast.packedGroup 6 0x12340528de10c72220474a86a70d323cac7d488030a26128c2cd88a496831a9c5198f690efe3afc76482a50d4e018c9aa8169077e1e1c3e4848d014218e434c8f2b1fea3e0c1328b41099207d47104b418c7200fc2128f971f06073c70a87690b8e03f4905430381360c0c09490ba8467171c18f83bd0466001a46cc22d289a0efc46c8d371a7e13240318df50ae2351259ec9150a2a351a46cc6a7091a2cf4264816d146626cc348859b0a26245487685c7107a3afc69d863900c63b246fa82a51a2a236434c4b3d877e350a31ac9a3030218d259dc5c702bd24164828a3e8c5703c40ac862a967316749b34b35a07a3f32552ce17133e2a92116c6a7045a0fc2596cfd51345161624685848dab1b5499945fd891a1a9c25185fd03351af635e907c916b36e487e8e3890070e0c40144a9895222d2592c62315812c7e8a6869b13db1aac07549a38a5a11e220dc319083524fe6ee912d1d09155e075893e895318b424684790d4a155c2ac84a90162483a484c29924191fde0d989a3163e27b21aec35d08f10e6e2ef866121fe0e6a335d14d0d3615fe35880ea8a5f121467189091d090d1e1a3834303624e2a14bce8b283e3a12061c4850d4a3afc41580c30afe0a943ad87f684b318b424686a524b20a5c335852f241e1bac8e2414784b2051a536c4bf0cb1056e6a08a6d1bba056c7424adb9a8229b41bb8e84955b05c44ee4a6d9d3609c46a042d594da2ab456d82d509422b7258fc129038a06fa4f7c1910332378a4dcc8e104de31d20dfc9b9149206fc4f74b1da0720622564d2191a7529965758cf09103123444049dd9e6a02aa4edc11f1c3d260657e8f2503ae2b241fd4877a84a0872431c6a10c4a0abc243840d04de1d147fe931b0fb61f640cc819710d63afc41c86531da63bbc16885550b7e018438888630bed07460e889da8d0f14544c04309a2b622720e8c4a113b904160b4803b055e121c35082711eda299443b878300161a1c3cd81050612074258dcc1d1842179a43ec51322c921de43b887d10f61e043f0922523ce02aa58bca171d292a062458a8093970a1c58b411f87d2005a07cc1810c92047c07c83688583121c16082a51395047e08f8d2695a7122422a90e115a523367ca853311992c6687087a685fb0a0c17e4a3999be44b46504143828628e258bc5350a6e4abc90045ed8bda40724dad1411f1d0bd629d818b082e1d54a1989b4847b03a4974823d00920bd222cc48b08b12bce245867c8de71bcc3c691ee85eb1acc76c8af3233d01a617a806892e732b40ce8c9687f718cc1448afd1e4a075c89083fb12e52c4e6088c0d015238c23e0d0130e761f0253cc6ad140b177c31990d285a318948ee420985a20822022c27500890bfe24582fe922f121c48b48fb84e623ea1d2c3a51409089e13382268f3f146c3cf490d82862432129d3eb04a526ae1678d248a5f11dc29742f581d20bd23fbc48d23ad082610487f68a3f2a8428f48fb807623ea384c7091dc52466264891892f3302c60381d08e9f1a2c3a7496392c6080213fd3c908ee09fa088c1110ed1231e07493b2902329e472446b5997a33a45908b1d01510df635a837c8fe332ec6708b1b162e02a21f4c27307d21e1c3c187c90f36231c4bc87f1135505d60ba81eb07d2445440849ab807a26aa51cca391969196e32d84aa961b103413382de960704bc581446788ce0062581c03700ae08a48754aff9ffe46c2577c0e712fa1ac491a88a888b314cc33a419b891211649a9819a95d71acc34d42ef85de005a574c1990322342255ec5a315791b763508e9c85ff168c17f86dd15790d16350834495c7122456fc6b303c901a607386b30956011c1248ed900d2026a366c0e90d992b5e12480e90d662c0c76b4ad39faa1e9a17ac04726461fbc17a92e095a3149c2458674959739546a14ac9878e1b1c0fe47b98b7a1ee2561c5bd12292afe200915e9577394c1918dc4956705d44084ab1832244aa408c31f007e0014082843700260882120c5c704d639320bcc275099205e440841238092075c161824102450a0618f828080bf09d402f415f8992057a555cd0f1a192aa63279377087d2a9e6b0831f1af52a968d68e1c95471b9c1c283eb03b647cc1ef4a91816209ea378c6f100412a365948c8f164a074248bcebf122d2a16399934293af19f44eb493580fe24d2540c53308f10a7614e832c92e725cc87d4a5b94b633224cfd33f20dd14fe0bf852d0a7e46aa2ffc5ff0322267a539c28f14e529d67a48c9e93a74ac44e94a738c66009403a8261223e4d02531c63328a5297e83181c68d0f1be437d86868af720ac2bd4a5b9e92327252cc5c7108515ee28a857b2009291613a93ac94773c9470f48bf831a021a192c1d7117e0a14192900c91e709e44794a3984f232aa4ecc191228245ca4ebc4d51dd64f3c53149cb93b2272c33c89d6823f3e1c32482b7023e06c246bd04908811cbe31890f511ad1cb602b93e28d5f064426946a98c662bba34ac72d0e5d1a260ee825c892b00747754073845a01ca249c49500e213b427488a285fb1abc17e42bf8a2a5162039c49308aa1aa42fe8493100e01cc01182bf0d123cec34a847720210c9619286d093eb0a0c0fb49f389fa0c6a397c72f08f1274ea01828d0c660e1c1c182610052076c0ee82cd23e60d3419d840122be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187a459c4bf09a213642a6851318c222ca3d7d0e319e50e5603986ab091a507c1ca84bf0efe409401891f686c3123435592931d3201cc24686ab2526438c24281991fa64d5403185fd19b9019e039848d017a019c1b087af117245b4a26816d1396056464f48b9922625ba3d7c48d0d562834949896e86c3019c03987af06c2513445c8cf3041a379245cc073289a1234478436180ce1ebc1b0853b017a06ac57481870aae22e46a34557817a155a45cc073091a196425f88b886c3123487186ab141a128c2cd89051a120d8463d49059c9e32023d7c06700e612343d7890522da513467689cb841a377a489cf4d0b4e03ac2524905817a2414075928d1a8524167a68d428f5f12343558a0d2526350a033c06702da02f403380730c6a1ebc6a148c58bba3a723d7cf49167d019e03388c50f5e241448980730a1a136426880731e26123462f8c6112b718dc1d78478922702f41f84905918a019c3d78a0d1a8d1ebe039848d0f5e23c628684bf1dba45fc41e805700c6237e99f8ce48f5f02f41f8848d0d5616740cc83950f5e07240978c80872b3afc4158395057d23160398fc7118a51340398b51169e0ebc1f748c580e6196425f8067091a513445cc59d0a2a45fc2a68063107a4cfc69d4067817a01cc31a80671d32350c5068f4905b633b4453c19902a21e443da8faa8c6b12342d384d5068e22441fc863480cf01cc7a68e99033201cc32c90e31e9a123405e8d431fc203944428503083a0b6ca1a93a712b6019c89c488582fa1f3a0ffcce919de07fc91e488384e209dc47088851bdd200e67383ff193d1a6680480168b5b21847bd87ed0e2a212a216ce3719761b6c71c43958c461a6212ccce102a23a22103c41d05b624120ced2af28a1030e212906480e701cc55a819c80e7030c12c8073077e081c12c8073033a2834316848d08f21a9492c8e731c9e22e41ca89131ccd0e56607812f0a2600d402b88cf1b92272c7018229010210443ba871f063e099c3e1839484b3067412c86a51465096612c80c3833a1a942469293033a0ba4039842d24421dfc0618e78885b01cc739425980e60674762825901ca336a12ccd3100e7067455a8072848f16b42a74073885a01cc0ce80a500f202f412380eb1d89091e31686a5091a496416780c904b2091c3f7425984b2015c9aa8e8c84b302f420c407384b20efc216819d091a18b4097880300e6237c4418e87122611e2039c19d05d2166c216812f00ae2834039896f1dbd09660ce862d091a11e41df842d025e200c12c888312263a1a12cc19d085a04bc40188df033a10b409788030c5a123423c85350a6e0efc02b86a5059e032412c841700e6393c76f8d330b362c22039c42d00e634f2401c48d0d4a18b4401442d833a1a94519819d091a1a94316842d145e4a4c174859b114e23140ce8f690efe030c90c8e808187166c246862d0332030a453c48d0c5a23c4246862d19ce3da40cc877f0187229c0614a2f885a06742a986a50c5a0ba42cd8a2f118b132482a922102ee16f44628784945f018c9aa8e9891e3229c45248d9a6aa339a216c19d085a154c76288d911be0394676888389920ba42cd80430d4a220a46fc0bd033a3b1456480ea91b31234506923b18f631dc4cf8c788aa712343529292885b0674174819d0b360efc762806311b218b4352848d085a039423c85130aa63afc39884c90086220e0b689c88e6344d46734553901220f42a984c920ba23c42a54553997a1cc4673442d8c5a154c75f8ec9054a220c79591bb031a3b241528ae9070e062c21645538d4a18b4404883d1a86132482e85bd0cc61ccc0b6855291b303a407388d918f50d8e72892d4833b15c40ce8363077e39cc7278e789173393c71842079a56393c69441d983b2081c46f86d087e303ac77443638ae20d8a107c45d090200e409792d523ea1dd43b9819510163afc40a843b08723b24889839d0b7e083a1b1c19d077e0d8c1f89193045a3a32039c2cf019213245069193213a34d40398d0887e31a9c246812f0c720fc474088039f9222e21b1c19d077e393c1b14645807219121b1c03906c6191622e8b9686c708b4743419d86c6336c2b8819d06c633bc1168ce100c60efca2e8ce8833b15c40ce803f084a0d8c1168803250a09c45178cdf221a3274440864519b9200e0ce8363045a12345178cbb19be1aac949880319b928be03183d1a6aa33ca0cec571145e0f441b1822d168632ec66f83bf19ba167441f819d14b52d0e51783d106c60efc5a18063091a1a9c251859b19e61cc60cc91350f1a1e447d387a30f6a395489b92c10e62327a5a1ccbf197a132449648cf81e205640c888ce945f0d8c11692670ae228ba5a0c6a709e128be63d83bf11b3517463c480f9e563e0a1e8c363141a010c46c8c790992485c6388179237a31d4404880f1f7e3af43ce8f0307a231ba46cc6ab091a4a4a1b1c3631cfa08b41b190e311b239b42b8806302d228bc1388377033239e2517d3551c6125d620e8755145d2366a268d308d3312140cc859d0a2a25d48f0464582ee132482a85150c890d8e11688d921c61a64748857106c63da43c28f031d0e395474648b59c6e38e4401c4c9283d0d8e7b4877f1d7a12344408691116a144c13883631bad1a6646c90e3168215c401f912d1ed21dfc75f91bb031a018c9aa8ec9054a) (ReplayFast.packedGroup 6 0x3da43bf8ebf005a056c08284bf03f6089c15287870ffa00ec1f3912d237606341048ea11bce2bcc6fe8f8701c61d42104c16915a208246f1840d070d08267928ad11c3e378c134852d070e1bdc1d94105805a3da43bf8ebf086a01cc08281fb833246ec7494105820a05a468e8f690076056c11382ab054e0a9421a8073005a31ac3bf88151d7e0f9c2408063225a46ec96b86c7031a07ec2968f87271610cc1c98209070d10ce3bf88150d8e122c2d185990b22005c26e84e50412114c01086d321bd0f9e3738e8e820b3da4016877f1d7e10d403981050ada06648dd8296820b056c113802d1ed21dfc75f843500e600ec08291bb031a44b41f341059d1e041414b43e7886a01cc7b48783007605a468e82ab054a31ac3cd877f102a3afc21280a50142120403191bb25ae1b1c0fd843303c603b410483e7070f3a841c3801684131e0c3cd87870ffa1f2418f820911f510ce15582a7054a31ac050823301da0e4c1f3cf950a6622f21c9ca3b1d4108ce3b485af086507ee6f38ab513dd056e11382ab054e10d4039802d18d63da43c287b50f061dfc40a8ebf0f0e1ff4212816900760294050827107ce120403193cb225a0e4c8dd92d7031a08cc68e920b0b7e171436384330b5a03cc0ad845309be20bc41b883110961fcc42786290262103c3f681cd0a32167a0adc63f05560a9c1528c6b014207ec313886110ce1fb442587f30e2a1c7428c840f0772056c70c91771cb51b1e37d86fc8b5b16f4138881502d200ec21980ed01e61b1c245869b0a4e168c2c8869f09ba114c0fd86270b591b1e6f18cf11c3e14b47c381550092091400b83731fb6103491742339ed21dfc75f83e72376063424092d702d209c41c9803b225a4f2c113843500e600b463587870ffa1f2411984c907ce10d4039802d0d8e3a7a313c6270c5241a2363c4bf1bfa2b1c39984370d361a7c45d4233899212fc31f82a518ba316c62c8de31d2e33c47c386a30b4e005c4cc840d0e6608cc1de8e1f0632012412290331fb5187e230843887cf10d4039802d1d250a26245803b2526149c579869f1fb211e479e86231bfa1ccc7be4227805a3da43bf8ebf086a01cc7648e92820b18cc5688a811baa1abc742402d859e3da43bf8ebf086a01cc0b4803b017a17e477788ab2362285c2ff800b031a0414132827104d20a249c1890b1ba63a247c391770b4a122c299840b0b2a187c0168a32820b3da43bf8ebf23623bbc00585ff142e22ac2fc82cf0f0e1f7c11382891d220abc350938702090a2621a807302d202f431982891c1a2a046d742899e4a0a24363861f07ce37445688dce87cf18cc9588a8107f6012466f42279ed21e1c4388e2b0efe3afc8d881971dde018400585ff11560abc2fc87830f361ff43ef843500e605a405e87b91ba630ac61783e7002e089c206831f0e2d0f9e0c6816900760e3c7c3840b09924154085810707ce06e416f47b99ed21dfc75f91b1032e17fc50b88ab1dde0abc1678787086a01cc0b480bd019a2ad46e889d30d27077c3fe87df184e005c113840d0d261c5e99687168e6f0a0c319818d03723f94130802927dd13163128655098a1182292c62504ee482c2e38f0108c2132426682210caa131640d8715112910ce3cd876d020e075409887ea821b189413b920b0b8e3c0426484c5099a195489485250e2a16c445040fd886e10cc002401380261e0c40687870f9203f4086452584f205a40fa8179156608cc26281310e6e149215fc59d0a2a066415f911723c11ebe0b4803b156115762688d1a87670ecc2ae46a38d721b141c586a28bdb0144a2185ec8f17135c26780208f131a6c046848b13ad1b9e5688e8a8db73174245908e8d6b122c34d85271bfa11e434f8a848d57019c667432fa8060a3431984d107d60cbc8549185066a077443b432f851a18cc26c87430dce2a8c0ed889b065d0fae146863326820fac46846378d6a019c675463580ce33d230fd21b0f061e6c01d84c920aa1ee408545579fb229ba2a6cfc7287112468098f750f1510be2898491176d0fb635082e307da40ea1f8c6250d423de21cad0130e7610341ca886f04461e244758fa0872b1a84809840d1e710dde31c8376870b09c413b8ca886ef09747cb82a3070a0e0c81743618c7238a498c8f8285d725c469040678ae2019c0b4837705d6019c1b080a5017a0fc491080730cb212343c28f0318be22cc2cd89b286ef0bac03380bd00e612340528361122600ec1bb81ab030e37640c8912d0aae10bc7404377891a029448983f1187e31042468fc70cb213441ca42eb80ce01cc246848505d61b6ca0f84bf0cb2409401881a523ee018c46f877e85d702f4039848d00ce02941b0891305d60dda217c6591f8e123421792cd09ea181c584437780764d5400584151bbd0bae1b08067014a01cc05e863505d60ddc0758ec51d390dde1758073118a3f1a175c199090a01cc4418fd301560ddc3bf8ebf226a01547438ced091a115432c93bf09a2136417590e123650e5626c895a86c3019c2a68361072a1abc6f2454d80e6123435582cf018a0d841ca861f0a9a3a8c316925911cd153624686ab0946166c16780c5088a110401884bf09a213648fb87851e06153428984790c5a315c31b461f80e60d841ca848d0d56128c2cd82cf018a1ebc8fc87851e0622cc22085bd1336)) (q (ReplayFast.packedGroup 6 0x5a40318487225606340d28013225a19b401682cf018a02940508ad703ce062c00b81b91c3a36cc5e894550d46144c0a741b9807647dc3c387fd02d209cc1f4831f025e06e4677873b0779079e01680a9007647dc3bf8ebf1d920a940b48063090e44ac0c681a5225a09fc6f2415b802600ec89680630152121c01682cf018a05a405280a103ce3764620815b1d2a3da4895877f031a3afca2a8ec90a260a9413f86a30316053e24a814e82b700b48638012815302a4086815b00c6019c10493551d2d082601d806309020694752415b821a02a4009806704650436376802c8153004c05481058b46122c2938f910f1102a6054801302d2019c0828e8b19c612140cc8fd2820b019c0b4803b0902018c89684d50886409400e93552256378c678818d025e1d640c089da81533d34009c02d002604140f380a8820b1acc5198e788153004c736402d802600ec01680a9020a08240868e651c5a056c8fb877f0c663afc5408a171ccd0826104810d820a043402d4209820a02a4016803b041208fc8fb823d0efe10b475f85f9142e337a11fc02d00ce02a4082820902d200ec05e8e371d02102c50b85eb0f1a382c3c091e4847b196425f8fc70b7a019c0548105041204e40b4803b017a47dca0f87870efe38e46118c291d7e0abc4bb91b11dde3a240cb85eb065e383448686928413029405e848b0b4a111c2ae853314663e44075808d1f8e1bc432c41058152019c01680130076029405e810523ee1e1c43882091c7a39ac6198c310466111c2ae8a81146603ac311872f0d3e3f1c74785bd04e21942119ce8b052e29b42974209820a019c05480131cfe00ec8fb877f1d7e46ec0c6848100c6069405280bd04123a92113c65927ee42a439d877d1f79082624585a5088e2a0451985330e0203ac04685951f8e196439381e38b6a42a2082c0a900ce00b40098169014a02f47388c471c8a31247428063020a2b6c0cc8e970916111c29980eb02eb463432c4105817a17ac4e9863311fe2a044768e968153019c016803b015224fc0548067002600ec05280bd23ee1abc3bf8dcb175a37545d78ebf237627bc2238af301d6012c77540a9807604148fb86af0efe3afc02d8013007617e44558a17193a2e645ce8b9b1b8a2e7c6e88fc70cb202a424584d10bce374a082c02d002605a401d8105174a36ec6e78ba11b8e02a44558ddb0f1a17ac3c091e51b6104162438067005a004c0b4803b017a44b407887af1c6e399402b82af081633748858fc711fa3a042458b1a805b019c00981690076016c016810d020a056c2218f4d27061fc450880ac82b725e473441058026016c0168105021a05a401d80a5017a056c7338a170f1a1e043d180ad226e09b455d415b8b4e244c26a8f4d08de1104075865b0ac504361579124820b122c02d802d055e029405e8913224a004c4bc8ad11cf900b602d8013005a04140098e7e820b016c2218e271d4a3a4c134892e805b029405e848b0a4e168c7c883b5011a244c1448ad11cf5004e016805b020a3da43bf8ebf002604340ba8ec8821b004c0828f690efe3afc21a8073021a056c11e8cdf23c205d635988dd2525056e0a88e8b0d664a4c243847120c10436575810480270414a1d81050b4e3da43bf8ebf014a02f400986b1021a19ac251847116d6339409781511c1a05d400b410d80261ac408285a71466018c9aa8f690efe3afc8dd93cb020a1e1c3fe81690076029405e8cb314724a7c00b831f04e61cdc0ba4013817a07ac0828f690efe3afc359869b252611ec08682591ed21e0c3cd87770efe3afc2128169007602840ad8057025e05440408e0d208e171c13b801282b7041429d8f690f0e1f244388465086a01cc2128cdf195e338c9aa920b0b8e09dc210800d099a4e7c262410d9ed21dfc75f92d70f0620343cd88150f0e1ff43e4887108ca10d403981690076028403193cb225a3b248dd816526aa1b1c5328cb3032e043467741059ed21e0c406879b0efe205475f87870ffa1f244388465086a01cc0b4803b014204140ad848100c64f2c8968ec923764b5c0b293550d8e0a940c681970412089c11f81e3196233ac0868ce883c74d547b487830f361dfc2128169014a02842649055054e33bc65a8ca30466078a153d20b197108fe7b4877f1d7e3b2415281690f0a1ed411f410d85620434a2a423f81d21acc12492710b360c0a113c209044e056a119c0ed1199089e9e5806309023da43bf8815086a01cc11e86b3047e089c82a85bd0c3617c42298cf920aa16f426481df1ed21dfc75f91bb032e205424080630d8e4d540b4816525ae3b243c1842500760284158823301e6137c41b87f302620fcc53e42278d6608f40318a3311b10826016805a82b700b40ad805a83f7187c2df85c50a2e14649ed415b8dda04140168f690f0a3c0c3c1880d0efe3afc3c3887108ca10d40398425116a3a340a88e5526aa3a0c66e800d00aa30047058e850a4a1082082c105005a3da43bf8ebf02b6018c9e58ec9054a07ec55a8e4111b203a486641fba0aa16f4898805a82b70414016815b20aa1abc2de81fb226238e20fdd13108b236e20adce811c6e16942458722820b3da43c28f030efe3afc0cc8e5523763a1a016cf690efe3afc21a8073007600b40ad8105099207ec1048e9b1d0a3a5c896863315023772104c43500e6) (ReplayFast.packedGroup 6 0x4d544cf91e10392018459082b302621fa20adc067029e02a405e80a50002004c0a1810d01fa122401d8cd5046e335a0a7c0bd014a00040098143021a03f40338135891200ec675823719e103f600080a5017a03f409a8143888e15fc5194135a5fe019c7b48ea5090e03f40098d790b3602f4052800124ba03ac097805702d200ec3bf87830f0a3afc3bb87b51ece02040e682a50446101c17e40fda5fe03f475186ed026903f609a801301fa169451040fd826a019c097805700764bfc7b487830eee02040b4879b1cbe1dfc75f9123002611240a1848701523d9c96b92a71db60ac40a78e79059e088c05284c920aa29f42de80fd06b2157c1c7873b066e0bd43aa84ff0a0a2bc20a7d2ff026a004c76d8e988287019c97f8ea4826b019c97f8f690efe3afc09a805b0bf23a9209ac0bd014a00040758446821739242fc8ea080d728cc8ff8e94804f00ec26481fb20a900060338013259e17c400086cd026a042c24380271ed21e1c3bf887b1d7e056c03582af0bfe0b448ff869f0d5a1a0c5928de080d7004c00086cd0216009c7b4877f1d7e056c3c3887108ca04d40358df117ca2f9c8ff81430d5a3922013c10b026a000400986cd09c205a4035803b014a47fc3568e7d004e2c4c05687870efe21ec48b805a821701ac713801309c239fc09a800100261b3402d801323fe1a7c3568ea51ed21e1c438801307fe37ac753810b158104d68d680128217188c5fc4001802646b40b4806b1d5a137403c848908921b340a78f690efe1e0c3c28ebf0f36203478181b90a42398c26490d920aa118440e8201021600048de85c30b92204462a8eef236204d400590ed03760272000cf690efe3afc3c3887b0fbe01ac0098489154a37c45e780008403132470f8c5b237a170c2e48ea1026a35e42cd90ec83733a7c7b4877f1d7e004c36691ad00b6285c74c414f829e004c2708e72829f004c2708ead09ba12242908013235a39e20a1c42500264b3c2f880790892189421082772416171c42d86550b62118438a88ef103504d628b85191045042e0098d790b3621f4452406b826a004c024921920f205a412292cf0c02042c244806b07463ab401d91ad09ce3f340dc8f690efe1e0c75f879b101a04ac0949219048a012444e81d701f6456c0a783890bc63a5c0a18ffa826b004c0958245259e012475684f9026a13f48ff8607113a3e047ed80fb116226620dcc01309c23ab426e84891cee1484738419b8d7616cc0ca410b80264ba496780bd0cda0e84085419584020a74101410b802646b4009810b25d23da43bf8ebf02b7285c02d410b802619b427092e90076042c5898e7c8217004c97492cf017a0e847b4877f1d7e004c243878710f64ba40ca8eef00164b3c2f882af05a246c42ff80bd0fea042c0ad91ff15821a7c976410b9ed21e0c406879b02d200ec264905d013a042c2de812906320de20cad2e900b5056e58b8e42829f132482e8f8b0009050e15291e0821b4a3c2bf91fe81f32adc4e681c5155d02a621a80130912115424380a5017a03e408680e9059e3b6c35980c514662c242cd80a9033617ec0a184dd09ce13d427d84fd11ae1ae43a78729029e33cc2908ff915a6327a0a7c70f090e05a4009844900ae04bc76f89b50582065c22f8819103e3d6444c814f0eba1b644f3414f93c21c444ef4143802602f405280f9021a1acc5198b09033612242cd82cf018a03a421a8455090e05a422484570036015481284451dd61ca434585030a0218241e8812f1dbe26d4160819508be206440f882d1132138c4f189c30daa2792086c4e101d503e624487ef259247540cd84f50c0e115c00d844481833b6c21140a9a68a1d5c89e409d807605dc867402d81d21acc124809d0a0e49c2009c14f002600b4031800b001a0434060803b09aa110c7a69025088232bc66f801d0b7a08846648649082a3272016c14f021a0304054801302b600b42d384d508863d344cc80f926aa005c1398cb281f3110c7a684d5088216f439980f911da4cec67740f98c7e18940a193ed1ed100b600980c102b602f401682cf018a03e20d2c5a71f5d056e05484870f5e053c08680c100264d547a68ca0829f043406080a9005a0b3c00980c500ae04bc2d384d50886409422083f9003e4cec35985e10ba24a4c8168471209a158c39983c9088216f40a786251ed21e1c00b887127b9053e00b83e926aa3872060c10d0152121c01682cf002603140b4803b029e06948fb86af0f0e1dfc3c1878510e23afc3cd8f0303ce30a46e88233031a056c06082a50d4609fc2f680171c1a09cc10481b9044e3a220adc0550016015c0ad4233802602a4243802d02d200ec8958fd300aa002c0adc15b19bd079e4158ebf090e0afa0d2c14f1d02066400980a9090e00b40b4803b1ed24d547e9878300aa002c66e879b02b703a432c804b213202520a7c03b225a018c0548487002600b40b4815b23ee0694895877f031a3afc76482a5029e079c00b82098bd61ac416780c522621aa487289f50b7a17540e7801f0e4a08848128bd12151079e1f5827f1751053e01d815b23ee1dfc75f8ec9054a02a43c3887102d2018c243912b031a0694009912d005a053c028901d204a16f4268820903ce005c13f8ba90b2d082662b859683cf189413c8ee6829f00ec0ad91f70efe3afc76482a50152))) (q (q (ReplayFast.packedGroup 6 0x16c15785f90f2621ec24382d10be24b8c2aa875b0fbe169424581e300ce02f42a6861d04460b942038409081e02cc2898519140e089c3ae82d71f8222bc44982a721f203e2153cab9038a273a059c5f90f1a028449180b31cd90a2603b848703621cb467b4107825e041a0f1c05b03c600b40728288853b05b40e5428980ee26bc00b82af005a393c99e82839e92329a12ac40123720b320f1c1990b3a15b403b8067005a02f402d82af236226bc3c887b503c6005c97a8255064e0a2c7a480b90356055c4ab895505b2072a12ac3d512b1078e02d8077135e04ec0164077850600b4033807701ce078c8b7825480ef01dc0168289052f039c02d4289888e0a22141c07700b509ce073844684ab41ac66c4203a2de00b20f1c02d01ce111c0b6802d0522039c0f1806700d21acc9d98cb719e214542ce88430b7a171c18b863483c7019c01681e30406393c8c98ae31d15080e03b80671c9e392a0f1c07700ce16940f19193099238f484e84e904fa36fa0f1c48b15be00b203bc2730902112412a805700f2019c01680bd052e464c9f181e30452080c2458e7f009e01dc13f8a81175e0c7213fc477005a28cc046848b0b4a3e4471f420380ce00b41418f991c3d078e139848104aa015c9f19193006a04bc14b8067005a02043b98ebf23763b240c682a504fe078c62e8c5904060a0a0f1c27304aa464c240805727c604bc01a80810ee63afc8dd827f031a019c016848b0b4a1c0454085330b2a08fc519808d1cfe013c22281e30a190a5e727825484e709cc12a828980ce393c752428380ce393c73b42738b4a09540338a3304e613a4971860b0fa612fc13e909d04ff019c6f5427d89162a04299868e84e7019c749425580ce00b412a8273141e3a9a139c06719f1095601682551e9209cc01680e504f318fc167853b0eaa107416d869884e700b412a8f490c7e0b3c033853b0d5605b4206883f04de1cec67882599466111c1dd8975083a3faa12ac067005a14ec67c8b1d0f9d09261148b0c847f14c43938478847b260488d4237850e387a119d4410059079635881e48463013c8614203809e1a8c77541ff8a7605d695184710d5a0a3c0ba82bb0cce02e41d888a882eb1ab438f85db051e18cc33382bb03d60982066c633091229cc22b84e706b900b601680011a6205d406684e10002351c0668659097e00044968d3a82eb0334245802d03fe00041018b5516a605d46964203819a122c01680670002080c5ab8b591a5e05d62368174840700b40008d310c4a0334a3291ad00023f1c51993570b7a1a7c10182eb0ca1080e1198868805b019c0008d4b040607ec0ff80011a9203348d6802d0462417440482339d7e000402d88ab1a7508c600085c71a3203342de8245046200b402d4231819a01244e08f81002d00b6066800101d200b435985bd24e213c42cd8b3c8407033428a859d040608cc8378199090a019c0008ebf105644d48dd823100aa286c69c423383fe00046a4868700b5089e27583d7266901d603a86010edd08860008c80843700046a440cd817a03340fd8001120908068c085f883ff019c0ff820100b6086c11089af002d088610d8201000202f402d8a1713a61e348778d0a805f00bc130854903ba2afc166402f87120954017421b8002352a104c00100ce352a101cac30059080689881ff00021774698859d0a2a2b0a0ffcab503f700046a341eb8e4a0e0c3a941b98a2a109431281b8836307ac0078487036207ae28d8625090e1bcc210800b0f560af20f3d11b051e18cc50c93c121fe19a20dcd1830dc506c600a908882cb3f5434486d082b700d409791690239053e22e843a826b0a7c78c911b009a18cc7dc8afd13020f1c1768fa0826718443058ecb0b7504c602b82af2661043634f929281fb02ac75c924a819b28cc99c8446818304cc84583010bad02a653b923305a1018626b8020805f00bc10d82cc804f2bf4704401382e24594141842e8003029405e80130002030407e801300ce0004013806125c6466c00d80a919b228cc30384448153019c0308f690efe3afc009919b00aa3af423185a5004e03f40b480010076121c054912b117e326a030c02701fa019c000803b00c202a466a8cd723ee079c3bf406181fa004c03380010269009e03080fd0026019c00084891ed21dfc08680cd004e33ac99f8cf0819b412c674402780261224098805508ae13b4006810d019a3da43c1880d0efe3afc3c3887108ca109407e81690002112405280bd084214940138ce7100632c40cc91e104fa075c1528fbb22ee06c4666818b04f227aa013cf690f0620343cd877f01fa004c0b480010912112499f8e631652009a098c10d1ed21e0c406877f1d7e1194212806101fa05a4000801308921cc49aa8165165233bc0138420821b019c7b4877f1d7a3afc212806101fa004c0b48001091200ec27485a5233601542318cf9090e44ac5f7818d0c4a021c65140cd80ce03f40098169000200ec05280bd01d603342d2919b153e01544cb818d2256121c67c40cd80ce3da43bf8013091203f40308001007618dc99f80bd03fe32fc5468cf080c3004c00080a5017a0184075925c80c302f40528001028603f467980130892053c05e80a5000204340ad80fd03d6118440c84890d62128c2cd84871ed21dfc75f92d70f0a1ed406681690332) (ReplayFast.packedGroup 6 0x1e3a085c20100b503e610080c101f2042c71d8cc101ca4afc95b8e490c5636f2085c0f90216019c060821b0c6a039495f92b71d4218ac6f3421b8182086c0728cf684432bcc7ec80731e7a1b440718dfc843722ac3c987df055e169c060802f043608843e781830956005c34f93148443111c677421b91561e343d180c1226e37a4a1e8cf6821703e403380c11d1e338415780e50f9e4afc95b81571d12494c6e940f980ce080401780f91c762c0c74740f98216080407c8e49018245b4719845d005e00dc5cb40f9840203048b680f91c65081622e839e821700bc1148481006e03048b68067040239f4770845d0ee637ec75f8bf30332042a100c0211d3a03040ffc0e70b4e421a060c0011a9203040a1c0210002350a060c20901821ac48ff80011a7603043588143156a4cec1919277005e077c00081ff002e31ec695845d063e4b543b982f7226243fc56741ff8b4e4cec00080c10d6249dc8ff9267190201dc89a41e386a60d0409b8aa08287000406081e30d6249dc2d380bd0286128c23d822123fe169c0008ae91f1e01de0008d3100ee34ea0f1c5a70d620c1c26a84a307f241344108184819b1ab494940c1956a016c0f180170002351c01080011a860824157802f142e1e4c3ef8b0d04461e3c40b878d0f860224243840d04ce066498d869f03be019c0f18001017a169c8ff929308de030420e8d3b00c6080c0ff85d70c3608041e985f103d2114c0668573158907fe2de866103fd080e51f825514fd08065258255155d07fe2d385f50ac5078e010800114ce350a066cacd120e2902035d0ff2782298a017c02f14f201aa039c293061d01ae0338073009a0a4405e806b050e075c9fc80cd0b4e4c443018085032e3dfc7d085e31ec63fb4196851f06760ca49c041978b4e075c890824308e24a4c309820512c622c42b140858d8a18ec956406b832e0214039802126264bcc50e8ce91d06055c6ed909d01e225a425f806b28be3a520dcc2530363122422a4197a88e01ca042c073288e33dc0428a3326ae1a9c73e845d00c601cc148802101f23a6c72191cb0bf103e622e8b070ee64b52042c06300e60a4404280671f32042c73a878f08ba4b12042d3571cfa00e422e8085019b008474e4085890201cc14893130b4e10740cc885105b6221c521823b14ba287a03bc78f102e018c240845d089e444c2f884dd00721e343c7880b0eee449c0428129019901ce53c821a805f0084000802f00e6345c5688d1280e700bc2458021156a385c2d292bf0a4e041465a8e050e0a383c22e8362805f00bc0008d18805f00bc03980671c4638740108e171be6285c3c687a300ee32d4a1e91371b6901de01780731c3a019c7118df3142e1e343d180211c2e45b47028bd5226e19146da82531c1d01ce8e780211c3601cc2d380771c3e381c07c80e5196e19146bc8e1081f303e45078cb681f34a3c3228e10819b142c11184bf087a186a03bca0f0b4e01dc6598e031be217e43c78d790eee383422e92d480ef38242d380771af2384a03bc645197100be71280e70d621fbc484934b232200840178cb31c063854706817f08ba45d46d9402f9212055c07386b1232200840168aef196100b602b812f27763b7a010c0cd005e00b4010829100ee4d2c7124077819a00bc01680210522039c03b8487014203e4727897f1c3a380c35891930fde383207cc29101f2065c65691911c09065e8b7816d052232cc65a85150b3a0a64358898a81f30a4407392bf130e32d2066c02d0042039c4bf80770c4a00b401080e70a7603342ce80f927e63c449e382650f96005a07cce4f005e00b4010829100ee121c05080f9002e0eb40dc8cad242637fa07cc59d005e00b40108291052a4f1c4b940cd805a00841488e21005f00b401080e720d603e4066802f005a0084073806700d22b8c2238cef1d12464c73a40f9819a00b401080e7088e39e4016802101ce111c06685c702be05e400b93c71bc9033672780cd04660082066c16d0b3a145401780cd19ee296466d40cd84060082059ca5114a619cc527402f805a008407381fe804300843568067005a14ec05e828f0c6605d4916871f0cce176c0598f4903d6005c20e8f37073609840fb86c1015e00a401740b3804200b414786ad0c66199c502805b00ee02f40338a0f016617e43c78777156a473c0f1853b019a39e47108ee11d1902ce0108ab503c633ca010c05b03c601dc0168021016627040d8801701f23d2481c8ca081f3078c03b805b1382005c0d8802d0faa379450e8e20816700840f18ea2804328cc01692bf00b601dc1448021016627041418016816700b495f8cf68043016c01080770bf21e3c3bb802d257e0a242d280671bd22a0413e92d509d23a4413f845d1cf9008602d80770bf21e4c43d802d257e0a24223808d0b4a122c1578487017a270416885550be21d6c971801701f21bfc38586110a9a02cc289858f09ca008207cc07700b60abc34f85f90f2621ec24382d10be24b8c2aa86250f221ed43ef878d10d61e542d281e3014203e42de86130402193c39c8735044e0b9411282a70e0e223c42f8f590eba065c14e83ab084e10ac2fb429d80ee17e43c887b505390a9e03b8625090e00b405082a712622bb4210807f0a820732153c3ab0a8e109c474817d1bad089e16c835f14f623d41d540f980ee)) (q (ReplayFast.packedGroup 6 0x1d6c97e818d032304bc17f88cb02ae2bfa031d31300be00bc03392bf0916006406082af0d42189429385a1059e18fc05e87051992018c998875b229a4bf42c782ff09d605fc058861903520ff47db410d80be1684293848b1f224afc0868b0502c632aa086c05f005e019c245801901821a8431285270b4217e4098878f0eb628cc38288170b1e023403984dd222637dc0c183688183017c0868705018104360c881988183017c293848b08f2188c0f5810d003200bc0338e5703064c4c11a8abd018238420ccc05f0a4e122c23c8623257e07ac0868019005e019c3558183262608d455e8cb7018312fc399826b018106460f5802d041e00ba0b1c1830aad043602f8019005e019c31f838f021a45b495f8cd902c6372c0bf82fe821b017c0178067021a1c1400c826f071e0b3c31f840d229a107417f817f01622a3c22e81631ba9043602f802f09160064137810d005e019c02f92bf16621c146718527091611e431185a1005a1b6c5798fd91e7a37f47ef8733194a20cc329405f805a00bc033805f032233c48b685a701ca484c99187cf287a39dc74581830956378c00b869f1426233c11b878d08d221ac522419180be0064016802f090e1894350916d0b4e064400b818326261f3c6598cd704d607920c8d16d00be0064016802f01f2335c90987451ccd03e600c8863005d017e00c805f055e00bc07c801702bb1a848f185f880bf00bc01680f900ce45b473b805f041e3a2a02fc02f00ce00b400c801704de0b3c05e928f0372378c4f781ab00bd03e600c82cf005a00bc03380bd03064c4c07c8c5d18b2387c8b685a704d608a473b8a6f20ea1b2c35d8e8b03720a2c0ee894513de06ac51e40f9a626060c00c802d005e189435085f902121f543c685f117a22f34435880b22da169c7018a6f007226445544019803203e40ff805a823b1a3c23c40f980b603e401681fa81f32bac00cc02d00ce008400080191c8a35041398e968033008400080191a3e0084000802d0dda34f200cc02d0042006407c8ce722de390207cc01900424afc1398cbc8033006400b8019005a00bc01080f91c820a440738e1504ea04bc14040f984e6016a00cc019005a008495f82951c8100667a4802d004200646ec82731b750066010801901f204741488cbc823b24843c6878f0eee1e8c0448057053601340c880a10176055c078803502b641cc0e7846681f300b40108def04e6385200cc02d0042006465e827319cd0066490878d0f1e1ddc00c820d005a008471782731cdd006601b8057014210940978081011200dc07881590032078408e40c18b8e4dbc8de405f82ba081a016c02d00be07fc01780f90c4a07e4212802d00be12140cc8fb300b603044e893131e9236da07cc05b0402107416d80f884030804016805f03063d2402f87cf03f200bc0338e2719f2497c6f54201805a017c989841d05b6016c016805f262603e60cc802d00be15b40178067017a005c137816b01f2229c3e78cf883f30824102802d00be45b41008e092626016c060c199090a00bc0fc80c084130814016805f052245b47044205805a017c0ff802d00be08048b6805f005e08143e7805b0faa336a102c05f005a00bc0c1840300b6066424280c191960302100c02d00be07ae8b680671cfd079601785c7084a028490384bf0ca23c548de402d80be079407381eb04021acc016420182ae450a0f5c05f03ca019c010806919d9079602d820100be00bc01086a1142e0abc3c981e50fbe3ff400b81eb0faa377c50e8e1a840300840338e9e83d707ac02f8021197a0abc0f28a7483d740e402f4151883a089a02fc05f0286169c0a882090402016c05e856d068e00bc033800116ba34ec3a28017030207aa100c05b055e07940008d0a83d73e1c1c18a6f04aa3ef20a8c05f028602f494780eb1d5a08240a880fb113a017c0a191ff251e02f4244891301d608240a88199005e189496785f10d3e07ac8bd805a83d70004682802f0002340c4e88d0083cb03c44c24151817a050c94780eb1d5a139c96785f1091247fc04684550b4e2b042db91a10c1a060429680bd01d6023434f8485005e18fc0008fd50c7a135c2b1873320661bbc9318aab00b6264c017405f8042000402f8d4280ef26fc4de86731375017ea1d8001190205443c687a3226e342c296878d0f86022409785a7005e000476d86b300ee110c7d792971a3206042de805f002d042e2cd908681f305fc0d588f8818300bc1579288805f00bc0ef81e50402127c08580f9018211c447b81eb040a4f04073841d05b6086c00b8267044f05ac18f8a1501622a0a10dc1e5052e0302102c46f1522159a100c0f90fae07ae2d3810a83cb042c2d38a7101f1042e085802119da03e450780c08217019c08581e500b603e406080e712121ac40ab802c8217042c581802e83cb042c0178b0301f22ad4085848701f203040108e4101ce0a6448486b1231e079425593a102ae007418b827b0b3604bc37589d9136a37640c681eb02a9042e01780210182042c0738e450452015c07c8ab504023a5a085c021005e00dc07c80c10216391411491cf156a49747388e97040a3a12085c02101f2030448486b1130e055c0168e9681f3008474e80c101f2484c67b810b01f203040dc81af00ce00bc10d8b031d41086e02b802f021608a4100c151124a) (q (ReplayFast.packedGroup 6 0x29aa000c001154d0b9600093a285af000447142c18002234a15fc0010f2d0af600087fe856b00045af42b380022dc2158c001170d0abe0008b72855700046ad42a78002324214ec00119250a5e0008d9c852700046aa419f8002067a144c0011b290a0e0008d8a850300046b9427f8002321a13ec0011b2d09ee0008d8084eb00046a8427380023562136c0011a9d09560008c8284a700046a942438002353211dc0011afd08de0008d5c846b0004646423380023222113c0011ac1086e0008d5e84330004642420f80022d9a106c00116d108260008cfe840f00046ab420580023692101c0011aed08060008dac83f700046cf41f9800235f20f5c0011af507960008d8e83c300046c641cf8002322a0dcc0011add06ae0008d92835300046ba419b8002323a0ccc0011b1106560008d9a832300046d141858002369a0b1c0011ae105760008d8482b700046cc4147800236a20a1c0011ad505060008d68826300046b641238002358a08cc0011ac9043e0008c94821b00046c341098002359a083c00115f503f60008b7c81f300045c740e980022e2206bc001170103060008b6c817b00045bd40ab80022d8a050c0011719024e0008b8a811f00045c2408b83be286419893c121fe48c2044c765153101ce249831a805f00d4083402b811212ac074802b0a7601e402b805b09461a6c7a68073000211ec04f866d1b1e109401783d30e9a107416d891d002e195c573816f133a49b42b7832a80e73d3425580e9005614ec03c805700b6128c237847b00e6158c2b38157000212fc6d58d8f0c4a09c4905887f084a35b42de8fb3048a356c310938f0a0a0be41bc4089800233fc0728bba80e71ccc02d808900c500ae00084ab01ca1a6c29d807900ae016c67e802b0e6601cc6d1808982d2017a039c0010e9a107416d801715b205bc1368a2b152a15843308f4d15ba2b8421b8d888057000434d84ab01ca33f4251802b1b4600bc291402b8002128c237856702ae158c25f869b0956039467e827101561e1c4388ed30b7a3f1c6c4920b1ace0914310850506f23c6c01592d280cf000431294550fda10946c2405f84e203f202bc05b005a1a7c350869b0b4e12ac25180e508f611bc02b856700c60004336874d0e82005c20e875f1b4e33fc206816f11b6432404f8a251462363c337856f21ee486a02bc0010d3e00b402d85a70d361a8402b806300be369a031c0011b55017e00081570d3e12ac0728b0909461a6c3368cff243600bc3c387330ac20f4c3a3874d0fbe1ff400b841d05b6195c1de83b906320dcc031866100be088c04982df0a2219dc33c860f15c9018e3368391153219e42bb820280bf000430d86210e1a017c1a583490c0a1b2c2dc84f30a16023c0cd831f1ad9017e0008b91171a0c7c6b68049032a086459a4057800200b47a68d8e805f11c4237827b04ca1132016c01900b6000467680dd1b410066676802d003200bc7638001005e01243508625288e33ec12293571b0e00fc9368f7b0f0e21c476985bd1f021f9a017c02f00ae1fec1618e1b00ca123c06f805f0ff60a9425d86a10c4a39cc5fc887308ca1f8453b82e116962d348da405f80963f1c4a8809680af000435086251aca33ec987878710e23b4c5fc85bd1f8e361a017c021008e019406b868d091e1fec991944f207212ec1278cd1012e197c17886b717f644241cb402d804233b401680df1fae1fec9618ec7054a310c6228cd11c2e011c69f8f0f0446026c08c91a4805b008434f848f01be129a010c0011b4100660008265003200849918cfb04e209a41828d9c8043099496193231fae1fec81f86970042242c1388c45024500861329323207e1a5c3fd8fd71a7e2d3413781231a4500660008c8d091e00646748021000200646748c8d091e09b41348ccb19624ac431985eb15fa327c23c8cd506e603c40b48513243a0502010d44918f100660008c8d04ca09c41358c791f6232c2000c0190042018c0008cec8033000401080671d3e006402f8001005a00bc01087d500ae01cc70a8e01178e2f240278af31dd501ce02b800100424d5c7394057803217e43c787770f1a022401781090be21f5402b805f000200b4010807325c61dbc70a801b004a03e400b829b25e628740ab8dd901e2056a039c073000200847434073805e189400c86a10262248c38c8039084a17e43c788170eee1e3440581090df6015c016802101420c54889845d0be612c408784df087620d42e282b5240a209a031c05f000200b401092bf1d31017e0a1800180be018c00c8001059e02f4075914c80c700042459293011a16842938f91088e46b400c82cf00be00bc033863f15e63f64039869d23423cf4368856312361c2c37586ef0e96023c049808b0c3a061410f893b1d52051c95d4001805a00046a3805f80be00bc060862500321a8408681310eb64bf40c6863f0322017c2d0848b0a4e00bc060862500321a8408681310eb6163c27287d522da018c0c19313177e0da2086c05f0b42149c2458f91257e45b40868063198e2c540b1410d821a018c060805f003200bc8b692bf0e0a1d14669410d80320304157815d005d018e06080f900be00bc95f801901821a8431284870b42018c086826b0faa38ac0f2886902fe060c75f81af11563322031c05f005e006406086a10c4a18fc98980630262) (ReplayFast.packedGroup 6 0x64059827b141e0a74014812f01ce080c05880b9015e050c18f8267138a3aac52a40af8052039c05780b307f502e611182292826050a059c019016604d40a140b38542006401480e70406283c14e8077011339840f08089040a023c0fd874d0b4e0c8c2b58273097e1e82047c16d09923954420808b8eee1e6c05e4089854202ec00d80191cc20784507829d011207ec8c9919b04f902262d3881280ef0064507829d02fa060c13981fb05da0814245807703c20064245808f01d208c203bca9d0f3d00a600c8a0f053a01dc13d82a10d7e4a8478881fb02fa078426482730f4200a203bc019071e01dc10180191212055c85f81e10d6218cc5c986a90c822a042de873312fa081456a81fa80ef006478c8143063e283c14e82cf0452099c2c98a0f064e0a3c52a404d891a18b4352925928220672014cab50409006600c80e70d621aa4484918f003e0a643198261079e097415b86cf0e4a0e3429f81748033006402d863300523d2491680ff051e1ab477185db0b9e281433390ff009a04c4114807704ce0abc8708b190cea07e48c9823b02fe1d0479e8efc80ef3d2452a8077041a0c7c15740779e9218cc9168b1914ae1174091831f03f10136319828f0d5a199c5028ee300523d24991866d064e44840fb801f07164c4479b40298d5a00a407f871f0b7a02ca014c0b900420a3c02686330cda2b4420e8c350e822c8c82f8029003e077405d85590cea1e9c24f821f05b6022454a86731525013602d828f00ee02e4026808a821708ec1338118809b3c640eb804c817302e40108a690942127c3eb40b98d7e008203bc633051e14ec03b80b9057609841e1818880ef03fc03b859b0942127438f86750b7a144c48a407782161ab403b40b382be0aaa03bc633051e4c8c3368667022e4d0413094250c320f3c8cb83c5043a0b341a7833d026e06cc3fb8077038202ca08bc633051e199c3a487430cda48b400c801f03b6077405d83cf03ee0b341a686d1061e0aac17681848217016c147804d03ae022e00b826702610136301858d093e19d200cc28f2646045c11980ff0086016c0b5804d00321324356810b04aa18cc4e48a810b3a066a026c28f0cda0134356805b051e4c8c08b8233081a05ac10c82d7011605fc03581511151045e02d86ad022e29a400c41178d5a0e3c07f828f26460afc085c4c901e244bc519819a81ff473c0f24001844e08a40f5800104ce0bc4003404d809a08f2042c04d22360a7c4c040118022021413580ff006e08a408590371da5042e2de85c71e26079207fc069021d02f60208229025e471c017408580b60214a2081e4810b00440278085278e05e400b40858556013c59d8011809e01a407f8011017a021408b8227046e090c073810b0f3d045e0088116810b004404281178522016a042c069002202f407f804f044e08dc07393c7002e1cec571812308ba2ce422381088023013c29d86250c7e0b3c3508011010a086c0b9873b081a09bc7bb82590211021600b8085009d004607f804f00d23d2409892f30536055c08781e50992464c008815b030a28cc971919b264e257207fd3570261004676e883d10823af4008879b22a600bc12a40bd84fe0a4410c408584de05cc1ca404f804204ec312866d22da169c04280bd02fe013c0dc826d084a04bc9bf81a90916149c0d7811d01fa058a027c0bd0306013c00b40fd89ba026622e88c30629013e04280fd017a060c0bf85a7009e04ec034826f081a03fc121812f013202c4964888708ba094a07fc40d0cda060c09780ff022e0424143809981320baa08bc18302fe169c2458a33088e149c0d7811d05f602bc05884eb151e271c22e8fc11ede29ac09140fd817a060c0bf808522da013c034822704ea07ac137840d025e03fc0cc8a33088e0a1c04c82fb138d02f60278fad02610216027806904323eb409d85a700d2013c10c931302fe02f402681070cda0a1c0eb8603010a065c7bf81fd0bc63fb4196851f067a0cec1669380817b01a404cc04d050e045a027c13b01320574016810d017a03f4140804f1dd6143425f800504763d2457982930f4206520aed16d03c9026609d80210b4e026423d848b0912057402d84250c4a1a841a28bc117f212fc22e88691fbe06ac57a825282bb1094034862504fe066c1a28fb3097e3f7c12a409980d2043c949869f00b6171c312834504d608a45fc809910da00343bb87c50fa207ba09dc1ff004101a6a23813b05f201a495f87cf242618940c284830a2a0af40ae81b9084e3ecc2ce849105290af617c84c9084a4c8c3e78157257e061428a848300d218947d9859d10860aac02d85c7050e1f0415e42f980f200b43e78183002e01a43e78079005a060c07294470c860be418f813085f3107416d898280d319b4034429584ea05f40f5413b9e2616f428684bf2646099403c86251e9a4afc016813b052a005c3e582f78b3a061214ac885052a09b4a0d81a882771f3c0ab932304ca3b4c436886f0f361f147818edd021211cc09d42f5a8da0f6a00ac6cb2501004600a801126d907b672a810882a7391c58840cba7be14b41c18f871faa054c06589a2800b0c7c0b5804104ce08a409782f1000a07b43ce800d0ef20202178c12f0f8e1f243ce877b2762002c0f742ed8b3a44dc0c9837485d710744e3411783ae045c7b7813706de))))) (q (q (q (ReplayFast.packedGroup 6 0x8e0878135013e122c51986a700c2001c82c85a5233a33e4672877f28aa144c28d8ca703460fdc11f91970d0a055401181a680c3168c2458a330d4e149c08e81351052188c34f813b026e1e1c43886530e6637f425a808d1f22018209dc12300b504de7b68135817233da091d3b7021d048626a8cda822f18c407f40dd8c464d3a05cc10f0e26022c64086ad01ba016c05c859b0b4e048c6768ab5014203a466d8633007e05c4356811708f21ccc21786630bb6173c09090e1194d048e247810e824348f43c287b519e64acc1468016822f48f43c28f0302e2153c48f819b0a2603fe247847881d305c405086ad268a44f43178031097e501c46491f681bb0d4c1a0834d06a21b0c37f89951d5e177c12640d981b6111a045c08b00b60364045827f141a03fa045c10f01b6022c78b8cb88117022c06e80ff091a4a3206ed3090117022c11a800705923dac31c85e92391022e00c8cf701ba11d466d808b036e1a7c353824119f1037600b808b091e09ac0bc8cdb01d212942cd80dc81d31a7c0db40dd8e7605cc074408b9dd203fa038c51308ee097412f802506e604fc06a4035807e00cc66d400d8072117458584511f1210e421d820b098d001604e8e2101ba33cc01a8185025e001473c93b700b608a40068e8d00ba02043ba878100e24c3c6a34071891e036c78981b70a1a12943098503126d00360c280051cf24edc02d809d1c420374679800d100a351a006c229025e00d41348169076e1e1c3c187c90eee1e6c04080bd001a12fc9a681f0800b027471080dd19e6061408b8e8d00e2201c752808b1d321324090805b000a0d1400b8ea30d5a35e400c859b1a8e0a3437a412181163a64264816d022e3a3404e8e21030a123c0708ae317fe351c0fa8ea28117045c74681850116300c02d408b81ba33cc097809d1c4206149788d4704d205a4544855b14c21e0c21b808a822f037467981852796351c06d811726123a6208bc0dd232633ca04ec185022e4bdc6a393571cf20c6c06e8cf3024200d4247812f1ed21e0c8ff87770f36203474c809d20ba002c2de80810446188427d84a2822f3a340918d4701ba045c6794123a5ee0612090c18502424bdc6a341218d66048406e8cf300b61a7c0c28c6118be1ab418d8ea326ea3e3413885fb0c021e1c3c2812f02d21f7c3da8a5f09da139c19282da824303746798e8d022f4d5c9e58e78821b1acc02d410b8d4e0b2431c880f10a503760c280dd25863a8a06ec18518c2429473c80dd00b6317c7638cd11c42011c2e3826b1a8e3d14a108e9880d301a4507806281ff03fc008829c820f11e41878cc481ff000415340e98f9611a42a840e7891e44f42ee84d911ca175a064c62d0d4a123c2ee8663088213441ae40c5888a126c00f82c9247e402a05dc62d051a1c22035c09f00d502e6a3784ab000203aa059c0db25e902c689b8ca2815f408491e40a1811a28cc04cc0a128120264046946f0141026605085a70b360234247809918be30546268515015e247c0908b5a815f02641a186c90ece317c60a80c918da120c2d38c4d0a2a0ce42cd831306221ccc05780b318ce1244312801707c20f7c0ab828b16b6027c05840b38e6630542d38c4d016602e400c8b5a81730324212808d013e05c490d87870efe1f7c802867b10b2500c5ec9315002d02ce24185a7189a123c33792a301b62d6c04f81710163486c23280c2815f1ccc19c80c90b4e3134212848f0b3602340578c6701624a8c96180db166e2d6c04f817124361e1c3bf87df200a2164a01867117b2092400b40b198ce02345739403119502be241851506720324212808d06260c4424886a1002e24cc1f083df26da47340ab877f17b2486c14d8b5a8133123c2d3808d0d86429425380db18be03146268b5b166e301409784bf204a110402885bd14c22f62048c12f152d0226247848b0309013613886a10c4a027c019804c810b123c24582f680ef03ac538406b8122017a026c64b1f1900a6097809880331ab40db8000800f00b467540018052001c0008016800f0064246862d08f201ac29a8537134600a435292590a1a426c9078663230a3b1405881f280030064506816b00321234316847900d614d429b89a3092e00a4507804d000208dc13f891103520a040dc812f1caa13242f7400180321234316806b134600a43528a0f0002042c11a811904520c7c1788721000d0006206816b003218b40358497141e000410c8109044e07b4097859d1e61000601480190d4a283c03b81cf0e42000203bc267063e103400c848d0c5a11e403585350a6e125c3529259141e1324002810703363d0438d406b80321a9438f80190d4a12a400c848d0d4a01ac345941880d7006435294191e6e00a6035802900320a8477985bd0d4a18b447b848d08f2144c174859b122a0082035c0190d4a0a8490787491de61234316847924b2125c4ea90e10b661612014c0190d4a18b447b802900ee0432014c0190d4a28cc035802900ef006415091f080d700641508ef30b7a1a9490787330c5a23dc24684790a26283c11a816d120217740e7402984ea0bb40cc4019803200a40a18291010900a6044807703be01ac014408980322424101911b0286283c14e80af04f60a8404440afa23600a41c7806a8053006401480e7040602cc13d816b015e446c0f38142815f) (ReplayFast.packedGroup 6 0xcc04f80810ed20714257927480e310a413886a11f1a1e1c3ef80ab0c4a21c4328887b00663dec39c877f013e0b8405888570b9a1304778807d018601c443088670ed603043f940c3885222b4457876b0f7e030607a87688163217c7ac807081570aa411282e0815313042e640a38402008c00782cf0412000c00982710c4a1a847bc8f8d0f0e1dfc75e806110e219443c287b50f061ddc43d87df00663dec39a87390ee22004411884b10ae22bc4328071055a0aa41868033013e05c404e82e70b9a08ac21287bd025a016408881c6813b0b4c045c40f0f7a0226096930280e31a8431283ed05c60b8423f92d080c30824185909f0156030415a8285070603ac4b6400f800608040118209002647e4104806103ca082404f86250efe4014214800f08561454a2a87870f9221c403884bf0996110481285bd00a204c413b90530caa1cd407c87712246206422f4071980a0822030c4830c4a027c32e80c28027004c28a856d00c6008c1048099006a018445281e480c300d435682090006177489e84bf00c24dec85a873304ca160c2a54061a27a177435687d7094e1404075855f0c2e0bcc3819094806b166c04287d68027018c01182090402000c009803508fe018435680d7006647dc3bf8783102a1ddc40680e90332172c1ce9041029d01862cd80890fad00d655a806280272ad40d58d790b364974356800300460824019801301d5008e1008007802200040314003821e022c640800300c233b2001c171000601c466d8023000e1cf46594007826a01c401a8003000e02b43c1880d1d9e336a003c1230709000e0019329013a0184003807119b604d405184c90046057a051c003265233e2038c13500e204ec04e8cf904e202a422090250b7a00c48b18ed2813b01840b14071804602a41f782c90c72123c2209025228e006c1659014804b4ca4164848f1ed6034c012806d21e60b1c1c181ac8007018405c809d014633dc00b807119da048c05880030d42016a001c73b0c4a05ec329800310d102c6011812307e232fa051cced0046048c05c808b18fa31ec6398c750c4a26e43508f76813b33e401181230172022c1648fa90d4e15a2038c1230172242c4708cc080c3042c03880b10246022c030841d1902336c67c812300b6048c16d80a90172242c936878710e21f7c67b859b0d423b4c3cc82e705c610dc11182a505aa263a030c10b013a02a42b187330aca055c0308cf9024602e467b805f00b502760388123083a2a7c0588cdb0a5a329c09a852b0046042c3af807102460b6c051851308ee02e4045809d032604847c280c702460b6c21280a9011629240da8a4d0aea16f4640805b19f2195c8e041218a5614a429690e7211a3bec1a58f4b09e629245268573148d042e038848f024602e404582c911021a9c1ec40718b4e02c466d848f0152042c038856b23fa15943a589a324ca02740b081370242329a09bc48f015247f44d181230172022c67a8cc3194a04dc63f4161a0060f34879413784e23e9204ec02319e501c60588cdb091e008c09180b90116055c0c08ca7026e31ec6778cbf04e2486c3c3877f10e23af40388cf11c560272038c15705921a44038851307961f9443a41378302329c04587f91901048621280b901161fe44bd8c7c821702c466d84250152008c09180b901162be459792e516662cac587809f0c4a1a842418271240e05840c08b00816302c4091808b02160484639826b088631c2090c12304e209dc2218ca88217048c05c808b18fa33041348443196902c601180b9011602c463e8cef02163e94651410b891e03c2058c48f016203c6296889103020692058c0611e8e1e1c3bf88711d7a02c407880a9024632940858c9881e303c47a3877f1d7a1e1c43893890152008c0918cbf19e2042e9a68ed2816305a424786910a26329c822888d21b902a608780a902e602c401a813b026a4a143bf8ebd02ea44dc65340a982e602c401a813b026a04dc942877f0152027c0858023164e2cac678945509ae133c289812082eb04dc24789a30b4e135c26780a103c63f52090cfd501fd02a6672813701520484011813b017233bc0858cf1097e0d1404ec09d196502a6054810b19f102c626a8136815305cc24481370172169c26b84cf0142078c0548f691faa1dfc4d18ebd016102a60458123026e4a3c07593750be205cc26a8cdb084a47fc34f8035090604ec04f853b097e189413889a114ee02a492d8f7b0b8a1e1c3bf8785054a118443d87ed02021ed47a5881b0cfe0634424856f12061cfa0b9c1370216008c05c808b041231f457c8af718f631fc247862509aa135c2678cdb084a4dfc5968c6e826f022c09b8c808013120c9ba89610be20a941684003800600249b64137827612fc0b98271026d05ce0858007097e008c05c8c0519dd057e0af8cf282c705dc003415f8a2a120c312809f084a00fc061936d08d6119440480ad0c9a10fa0aec34106a209344ca4151867e4e141b8410b8216043a09bc023000a24ac676410b877e18e42468023024602e4045808d021604dc012900b0d4e214c1cc84db0ec504fe1fe814b035904de164863906ee03fa085c0230215023616480a1091a134426c83ef011a40742ec8360811b0fbc1648639091a0ddc0128ecb20160e9c8a3406181163202011c08b190204d401182710275)) (q (ReplayFast.packedGroup 6 0x382482a8d18803f27f402d82291c26464c704401381b20002008c1870002405c9e28824801f09c408940078fee06cc0df81c1038626da000c001001e007c000800700f215c40114007800e00843568062800f004c1048011000e0004245802926ae19647e388c7097e16f401584a30b36488492387870a3621c4098805b055609a47698a810c720802015c69f0d4e04c402d802b040100a600982090022001c0f284c903ea0084353810d040204c402f8049048a41549cd9432804328cc000401380224afc00040118002003e2b88012800f055c0bb87cf0411000600381850002004400740018042003c0008029035651348c980028053056ca268d830005001e00381e4804308b4000c01f00020082007c01f004100060c280070002079400785150e7a082407287cf0082055c4218069001e051c2e39447028500060c2800703ca0004008c73d0411001e0c2801f0042001c014800f09c209f40218209000200441444043801e196425f8c04805317f40ad8007803e00840038029097e010c6028209141a016a021c4bf180a12fc10480450086000a022d44d0411010e0008063025e1e8449484110555001e00380288083166c04284a4800f12fc00f8043041201140079323050e007c022800f0f9e055c0728f130b7a00040038143028e010476e884510821f243cd876108ea09ea022c00103f6013c14b4043897e010c9ab801f0042007c2138045007a054a022c09f0232050c0a0936d03a5010e9a2801f0096010a014c099003e19640148043801e0082014c659003e1104286902500a200a42cd82090006177477480eb025e05a40218119052e09dc1f489dd03260b02021c6a7013e11f4213848d0a2a47e4176877f0fda188c23c9259075e0aaa00fc3bf003d00a624684a513da128a00fc043040200a405085a709aa078c22085e10ba240b426a85a70ac61ccc89e84410b7a45b41048443000604bc00f811f0282086c31282e527da23ca00fc1a509aa169c2b183cf07ba1354812801f22da01148d78912808b1354812801f0d661792021cf4d005100ae13491668053169c0159463005207940158edb000607fc10484190356010c00184190ff2094a021c1e512fa082420c815a805700ac0f2853b0086015c94780eb077e01141004057877e000c100805704124f2c0ad40578a7601160278062808700ac0f2802900b2016c1df8043041250f43e780e5030601a40a382b118d60814139827b226e10343d487a50f921ff43cd8f17008a050a021c00502d2486c3bf8ebd226e0aac1df80790a76010c02b82008087056c1df816924361e1c049806310f611f402182b10c4a4e42021c05b02d2486c23e877f1d7a44dc03183bf00860804138921b0f0e21c43bf809f0b4e109429d8e2b00be019c76981010e6614742de85c50b7e04c49c788a1048a012416d899d1fb60ab41be841a80b3016c1df8043242608240b480a70f061e6c3bf8ebd0f0e21c42d38b090d3e00a402c8061032238ac13886250ca204242de8245025604a418440618052169c584869f0086484c1048169014e1e1c438877f1d7a01643c287b510f63ab427392cf09121154212913700c203ec1038e2b113a090a030c69f0be2120c04f85a70142268c31185b70fda19fc8d085790ade0604481801680b3484c10481691d5a12240218147040a09c489b82731346188c7b88bf90e66050c4cc84f9025500ae0f2805900c2154c2d386ad00560802030c0010b4e01da02cc00104121ac48ff927702b64f2c00140298052082495f852709161a4400940298a4e122c34882010052122c05085a30a4e3e44110848b0006519402d81690142168c2938f9100be1ccc3c58562805301e400980a5163d008e01681fa8027003c10080131466111c0828ab50d660a5c00880ea8027122c0078201000616940098023156a0a5c141914d0a4e03ac382811d05121374014402389162ad43599293052d004e3768201002203ac007914d0041003e007801300b2043401140598b4a0612011c3b50309004e10080130c4a008c104800300663e3413886a11ef61e1c3c187390e6a21c43ef87c90eee1e6c32880ab00b2396498382290b820b8415680f9006605c4045884b098603cc0174059802608043508023041209c431280031f1a1e1c43886510efe3af443d8f79059e003c030807d00e216ac2df81310412000c7c6878704e21a843ef80ab0c4a21c432887830eee21ec0198f7b0e6a3de4167853b02e203ac03d82a5262e0b8c34180b10d02102423f88190eba22bc3df812d00b2117c041407b80f64d5c0f5407d84120b3c29d86f90df60acc1078681054a03ac0b8807ba2ee0a144a140718402008c00782cf0412000c00982710c4a1a847bc8f8d0f0e1dfc75e80610fbe02ac43886510f0a1ed43c180331ef6119404f80a30a2e515403882e705c608ac156880d0e7200cc04f817100f601f407b84af01ea1ef43df883b0f5a17340cf930b087101f628b84290eda07543dd87eb10ba04b42e681c709820454259407b8a2e002c02c807b066e2a5c2a184b280e3008c104801300063e343bf82010c4a028c04f851728aa003c16782710d423de43c38ebd00c21f7c05588710ca21e0c3bb80331ef61ce423281710812103c03882d3013a20ec3b5808900fa002c28b8337015212ca03ec5170852) (ReplayFast.packedGroup 6 0x940e4818d0126095c8af4025806e1ec403187b2801f013c01280690142016c03093570096000c01485bd1a322f6c04f82711f1a003c7d2877f1c4e36dc11683bf075e384c70d80dd08f1013e012805b00c24d5c0258003005216f468c8005001e15c47134025805217749ab8e248003000402780248013002400040ff81fe0002081c1b70001032e065800082034bdc00040b38166000207dc96b000103e652f800081ef0c9400040f591460002079c04f05b503ae994800081d30fdc00040e7827a0002072c04f141103861fa800081bf49fc00040dba3d6000206cc11b0001035e9ba800081ab12ec00040d388260002068c31b0001033e22d80008193467400040c79e960002062c1a70001030e961800081834c2400040b18ff60002055d237000102a690a8000814f227c00040a3904a000204ec88b00010266068800081270354000406f80de0002046c2c30001022e16480008113013c20f4085809e0932041c0df00010196032800080ff033c000407d9d66000203dc1a3000101de063800080e3036c000406d89320002034c48f0001018e3e184b680b7013c02d40618002013c014804b0006036c7888f1d0a1a06dc91b8613263a140c145804f05b6017e49e898d00fe2592026c00100de084c7594043809e0004132805b04d209c47cf8e24805300a42b88001009e110426a802900863c4c0464043800200a422084d5088a006c3528a33018a0322014c0290d5a000402780290882135426884d9203a02847e3815d01ce0a34880403182d201b2014c0010882123c01884a30a021884000804f088a006c247804d01aa110426a84d90062128c3a78a330a0200a4268801d1d96407478980a11f8e0d94081815d0c2e01a410b824d008601c403b82a305dd01360008441091e00c425185010c420004027844109aa123c26c84a30e9e140480e8f131f8e0d94081861700d2016c1f28017054626ac1d240318002013c014844109a21364222801b1d9640740508fc7091e12840f18fd5231a00c417a860d1eb64dd419a80852152035433e821302a20932018c001009e11047658445003600a47e384a103c6135424784d91e2601840c380a1231a144c2688fd500f612fc018901d0006017c27c808501aa0b142c3805b0106466c031824f00fa40fc04482291c4e34647128e13009a491a031c04f00b609841328063045202264fd89a5037627a2031c04f00b636dc7138e1b1a3238940318e12810714e40028695129609841328082810b000406381250b1204fc131405f8002013c2208ecb088a007400d80291f8e12840f180850c3a135424784d90e9e3c4c03081870142463428984d11faa01ec80e80030636143ca3686050d8a1f342b6808901aa0594131818d0b16099415183c100be016c04582291b6e21d468c408b940627fc1af8a008113000406383a8810b000405084d909a23f5424784f70a0a1c3409990a90d2a049c7fd4063809a059a030c00108823f1c01484a103c6123c050918d09b2134403d84d5097e1114018801b003a3b2c80e8f1300060184000804f01423f54540848f010a0a942f8869f00b6001403182651356052403840638106013c02d806305c10216000923f01a9020e027805b000a08a470d892b1a3101f64f88a0b00fe269a03dc00108821354789841712de055c7e380290942078c26884d9088a006c00e8ecb0142123c0308071800201c406a8ffb00ef1a540a586470da101c600080c7260900a622084d51e2601cc038807700da00a203bc001009e111c24784a7088a006c0678eb3088240740508fc70c1a084c126834100c2010a014c001088248dc28185011f8e000c30e8069005101ce2c0800080e3000424784a70d3e111c220844500363acc15284d5097e40747898fc7000605a4027805b000a00ac70d903f04524ae2036c16d1a8501a600087030882140426a844500363c4c050848f030e01a431084a1019e05148c64069809e000422084d51e26061c0c58157091e13643a787030be216942cd84d1097e11140188ecb203a02847e3822302060d9402d800527a209941e58ffb21e64634152851300c60b8403392610dba3a7a033c04f285d018e027805b0fb61f643c08839015a3524a2b8d4a80c31364487918c80bf00042208fc70006287c02f8a2d0a0a14044d6946f00fe18544fb405f944e110480e8fc70002013c36b8a1f000610d402f8a1506b6225c42a881d08be112409789ad28da13e42818a23246e26cc22582f5145227dc30281e90b52173202fca1f00c20d9402f406186660d9c794844080970004025806501be196491b85030129017e4d6807f13ed0166000827124361e143da87870fbe21c43bf8425013e120c76986a100be04043f685bf0b8a297c28e840d1141015e000848f0b46149c08e4053a5ca0002028c0730001013e9db8000808b27cc0004043867e4552020d445000100ae01981528053252449a8940804735249e58e908043000403681a1019d007e0008537022d0056000801312de061c2d2801f01be00040708014803f253c35e8f2f210a085200ac01300a61694050896f030e007c7558021002a136c011851f146e26c408181c5144d008e386870b09720842010c50b0a2203ec3868210803f000400185a5233a004c4b78187003e1af48428f2f00421514114805a8043))) (q (q (ReplayFast.packedGroup 6 0x402d8007000a004491e87830f361ddc0b8803f0812103420784c9025e002c01782d9238d0076000805b000e00140088409081a103c021801d0017016c91e87830f361ddc0b8803f1cbe13247a2812f279602f40178a7d001603bc3728081064208943f187e9019230e2008c02301923a1c9e58083005a2d0474f40078046000402d80f300221cf474e8c4b189e05a40038e9f005a189409793cb00b23a1a003c169011603ac00380948023000439e8023000203cc0508f690efe3af489b8ddf004a14d400880531d3d00460118f690efe3af489b8ddf02d200b495880078046016c90d87830f361ddc70d812f017a249c21b855a8003008c02d8409081a03cc0078001000e34c40c3801100420014014827104d20e0c0138e7c8053008c0078e7324421e143da80830b3a3b340c68f031622222436f87330f0e21ec3bf8139013e0e0c04e8e7f005239f41bd828d006e128454540298046003c73985151056016ca2a80091cd9008601180f30002001c0c3853300f602340364011804603cc0008007004200440024021804601a400080f3000e061c010800f1ce634c402d8c190142167401480650132035403f8e09031a09a45568129018a026a014c023001e39cc2ce80f30002001c698805b24421e143da87830eee1dfc01d809f00d204bc766818d014e01fc7368055269e02043118229080a3822003c023001e39cc009807d02fa00141768dcc800303cc00780011a6201c497c40018046003c73980f300b600ec91087870efe1e0c4388ebd0eee000400285a5019239b400387330052020c097805d01022ad41148e7d1c12492c0758e7e8053008c739816d129a028c0de88c0800f008c2d2800f1ce648843bf8ebd02da001c4a680a312a606f46e6853d21b9001e011800f019239b4739805b24421e0c3cd8777007605b460b8083025e0174040822504520b7416c80071b9a134c061818f0a3606f41ab8f06800f1694203807b01b600a400384f914690006011800f1ce648843c28f030f6a1e0c3cd877f1d7a05b407984071112167489b87331b9a00040418ecd031a0e0c1f08989029900060118407001e03cc0528e7324421e1478188890e661dfc75e91371b9a027c0b688b7004615b40078e7307c6000473e936d1cfd01f604180472539018605080848097008c0418047016a0624041806500d201fc04a8047016e02d4128814508f100ce05785ca805747e43c1880d005600cc26090db0096053a02bc0a10131013e044806106da026a026c04d020201e2014c07d01d1008e00780970046013c6e680c100e234c40148e7d00b609c401980e70d3e0efc05d86251ef61ccc7c68783025e03847d284bf1bfa0012027c097018201c4011800f1a6200a473e805b04e200cc073869f00d20efc05d86251ef61ccc60c85a70142021c4d140238b4e0304038802302ae028404b80ab02d6005c53786cb0d76013c0658430809f0564011c029014201a4027802303624a3c06880c900e2139c0788d49000a486c3bf8ebd226e37a429689a315a618f407180be8047025c0278029018201c4011404f80b601a402b89a30c46025c2d380a10072039c34f80ab009e09c47b88733010f12b44cc404f8b4e025c05580e70d3e030403883bf00d2015c4d186230a5a02846a5812f01fa34ec06b84bd010e03c42f8804f000a060424180f3002e09bc08287d90fba20e43da867f039a15dc0e3410581f21ec431e886b10f202fa07ec02900d2268c29685a7012e00e402e845d062a1dd43b9880b102a41c44d484bf09ba47f42b1850903021a2c8134057812e1094082812f01820efc0388d4b1a1618949bf80050192015c07e8d3a820b025c90d87830f3614ec09793cb1cbe04146eb80c9000a2ecc1df8deb0c4a0162082c09724361e0c3cd878710e209c401c8fa51d8612fc35a800481e317ec06b40e18f36003c4af8dcc812f169c04b40c581e204141aa408981c20222030c0e100c10236519807d8a6601ec03486650dc2465c7f780c480df01bc046807c81570d4c1a089f915410266034806501060254024808500fd025e04180aa812b01a403280830131021604b86e9000501de0eb828500ee049412d917701ee0dfc27781ac80f301e40424003812a000a04bc0970005026e04d8002820b092c00140f18472000a023c0470005020e041800280930124001406580ca000a006d0db0019012e0b8804a81bb174c0ec40cd890615ea05dc00f1cfd014e02980ba817f028405f40cb8302032a061c1591f8501b60368a06810f01ec04340b980d21f5a04ac0650129025e03280968163030c05c4093836230ea031c071016d01861b58088809f16dc8d0404ba3f21e14781877f013e091c9a740378c662a1a014c0690199009631980fe803b000c04580b0801f012c00180290b7a016c0078927004a00740308005020a350a012c01d00b6012c001800f045201a403080290bba16f46a48d4304d603c415c8d0a803b012c0018061003a00941768d0a804b018429d801d030e00a42f080690bba1d3c02d804b0006003c11480a1000a2d7451985a5020e184c83b8544803b007403480a100c200a40028b5d0b4a1574074823f2091007629d805b0096000c007822900d2028403080290bba17842e885bd0b3a2d746a483af025e00c41358479045e12fc812801d0036) (ReplayFast.packedGroup 5 0x18fc116810300ce032400280250033007c00c8073000e016c013805301e208b47c6827101ae034402287870f0a180435087df0f6a01bc015801d054a02a40638031002e05bc0978086803f010c00c800700e2040402d8027003a1fbc11485c701be035c30689668033001c00c81010086117402d8ef50039006602193cb00a5001e00c80070046002c0218041013e47e40b8877f0f0a1ed47818039001e1ab455a8035000a0164444934f03261ccc311803701fe198c00f853500fd00e600c80230016010c0648005004b16740474023800e00640128ab5000a014c01a8089025e008c42387b7007500ce8c98d3a804b009401c80070d5a2ad4002847d00be48f4019877f0f06088c40a880d073a2a6c0a7405f800e1ab402d90db0121009602d800700be009c35680c9045a02e40688005008a166c26e802500ee0246502801c80ef08a4134930f00d33c2c014402589061ab402d82a5018e06340128a050a2600742be884d261d017e0038035011d006600c8006809f01a402740018002017a018c0a100ed008e0118030811f0004048402d804600b2046c0a101b902260118aca810f000407c4085814203da040c06901e901fe0508f4080f301a406c40738046033a037c001260d01b6011818680b300040e540558046062a029c0231a8501160118e9e801f003c7364043801e008c7394041801e306201fc001038d00ee00081cc806f003c6e6402b80020b8a014c00105bd009e0118e868043003c704401d8046386a00ac001128d0036034807e8017003c6984007801a008c00a805b0016001c74e8c6518d200ac002400d8046001c00a805b0016117402e85a51d3a48f40b8877f0f063bc440a8777101a12fc18a90350019005674880150192001200ac0230016001c39e8e9c8017003c73e40079a92003c011805b020239f474e80131c4a023c00240018046028400780f30002001c0058065010601f45ae8d43002202c40698d49013200542e38d188023008c6a18b5d00d2020c032807f012a02840028e551082203404280491a3202c47678d488017008c00380010016004c6a19193019234ea005c05b0002001c005812f01e601a4002800900e20a2c05980b71e9201bc00d80f5067e036403c893905b224da004c02300b6350c6a48acb23261674422883d1a7621ec415822d0012352a005c023025e109400c8d430992464c69d8073006a02e4064822d01a2011402080051a96137446a81d11596033441e4007800e002c55a8004801700040038005002248f43c28f030f061e6c3bf8ebd0f0e21c400e800b00ca020c069805b014224646f58bb51bd202647158db68017)) (q (ReplayFast.packedGroup 4 0x88c009805b00d23d1a00ec001005a011200dc05b04d2005c7a381711e6600fa00cc00100fa012a005c0010012003c00680410032002c023806080330004020801900ae008200cc01700260024000801900b600f413480ad0f0e1e143ef87b5007e00a40948223013500660b88042802f06340064013854a003a006c00700120032007c001012900260008082800f0194000c0070012016c00b80011f1a1e0c3bb8013001e008402e92ea8027002402d800700023e343c1880d002e00640098ecf1c25004e9e58001802e002402d80070002346400590751a75000602d8019000e01c413c828b1e92004c031801b01020cfc03c80e5009a000200bc00900b6001c00b8f8d0f0600743cd8101003205c49e5809309921cf4948808f005e00146eb859b01da01ec06d80e901f614cc0aa84eb09ca1cac02a919707021a9c046401d8012016c00380171f1a1dfc00c800f02ee023c2cd806b136602ea00bc10100120064019800a8013016c00c8007003e001c00b87b10f023e340044017803a001c135826f04e201d407880d109ce13b40d88017010a34640388f4900a1007600c8007003a002400fc07100a23d2413c40098192001c31f80050012002a00ec0c9003a00640038f8d02e21e1c3ef802b054a031c0c680590b3a001200ec0070d3e) (q (ReplayFast.packedGroup 2 0x34008808b003a002c000873d09a600140698db68003003c00b800100120034045801d001601240b8923d0f0a1ed401f812900050036004800f0002003400880191a322d7402480608023003c00080070012022c00e800b009e0064009801102da034c036801480270024000801d00b609a400d81290136) (ReplayFast.packedGroup 0 0x3c00b80070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32064 : (runProg 6 (evenMask 217) (s32064,get4 s32064 0) p32064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h38 h64 h74 h80 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5086,Z932,Z932⟩,⟨(R u91 Z1596 91),(R (R Z6530 u64 64) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2630 116),Z7525,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3833,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1124 85),Z5431,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1971 37),(R (R Z6730 u64 64) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2828,Z7782,Z2828,Z2828⟩⟩,⟨⟨(R u10 Z475 10),Z4348,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1251,Z5968,Z1251,Z1251⟩,⟨(R u108 Z2261 108),Z6918,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z707,(R Z4826 u8 8),Z707,Z707⟩,⟨Z1476,Z6152,Z1476,Z1476⟩,⟨Z2409,Z7126,Z2409,Z2409⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5139,Z985,Z985⟩,⟨(R (R Z1658 u80 80) u128 128),Z6580,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7560 u64 64) u128 128),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3873,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z5510,Z1141,Z1141⟩,⟨(R u104 Z2057 104),Z6774,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2863,Z7846,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z554 91),Z4540,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,Z6007,Z1329,Z1329⟩,⟨(R u37 Z2291 37),(R (R Z6981 u64 64) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z761,(R Z4893 u8 8),Z761,Z761⟩,⟨Z1509,Z6269,Z1509,Z1509⟩,⟨(R u108 Z2462 108),(R (R Z7162 u64 64) u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3745,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1029,Z5246,Z1029,Z1029⟩,⟨(R (R Z1759 u100 100) u102 102),Z6656,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2754,Z7673,Z2754,Z2754⟩⟩,⟨⟨(R Z323 u8 8),(R Z4008 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1184,Z5587,Z1184,Z1184⟩,⟨Z2122,Z6826,Z2122,Z2122⟩,(R u121 Z2935 121)⟩,⟨⟨Z643,(R Z4752 u8 8),Z643,Z643⟩,⟨(R u91 Z1382 91),Z6046,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2339,Z7025,Z2339,Z2339⟩,Z3192⟩,⟨⟨(R u16 Z790 16),Z4943,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1528,Z6365,Z1528,Z1528⟩,⟨Z2548,(R (R Z7342 u64 64) u128 128),Z2548,Z2548⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3786,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5338,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z6688 u64 64) u128 128),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2797,(R (R Z7731 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u104 Z389 104),Z4160,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1224 u8 8),Z5739,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2194 u44 44),Z6853,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z676 10),(R Z4785 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1403 27),Z6106,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z7085,Z2374,Z2374⟩,(R Z3259 u128 128)⟩,⟨⟨Z885,Z5028,Z885,Z885⟩,⟨Z1549,Z6458,Z1549,Z1549⟩,⟨(R u116 Z2581 116),Z7389,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),Z5091,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1614 16),Z6534,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2677 116),(R (R Z7530 u64 64) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3840,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1128 85),Z5443,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6737,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2833,Z7788,Z2833,Z2833⟩⟩,⟨⟨(R u10 Z482 10),(R Z4384 u100 100),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5976,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6927,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4838 u8 8),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u85 Z1487 85),Z6164,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2421,Z7132,Z2421,Z2421⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z5143,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6584,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2708 37),Z7640,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3880,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1155,Z5529,Z1155,Z1155⟩,⟨(R u104 (R Z2061 u102 102) 104),Z6794,(R u104 (R Z2061 u102 102) 104),(R u104 (R Z2061 u102 102) 104)⟩,(R u116 Z2892 116)⟩,⟨⟨Z565,(R Z4576 u100 100),Z565,Z565⟩,⟨(R Z1354 u74 74),Z6011,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2307 101),Z6995,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z771 u80 80),Z4907,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1514,Z6276,Z1514,Z1514⟩,⟨Z2488,Z7170,Z2488,Z2488⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1034 116),Z5261,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1765,Z6668,Z1765,Z1765⟩,⟨Z2766,Z7679,Z2766,Z2766⟩⟩,⟨⟨Z343,(R Z4024 u8 8),Z343,Z343⟩,⟨(R u85 Z1190 85),Z5605,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u10 Z2135 10),Z6830,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2941 121)⟩,⟨⟨Z654,(R (R Z4758 u8 8) u100 100),Z654,Z654⟩,⟨(R u91 Z1387 91),Z6066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R (R Z7035 u64 64) u128 128),Z2348,Z2348⟩,Z3202⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4957,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1533,Z6380,Z1533,Z1533⟩,⟨Z2561,Z7357,Z2561,Z2561⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,Z5352,Z1107,Z1107⟩,⟨(R u37 Z1885 37),(R (R Z6707 u64 64) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2804 u102 102),Z7738,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u104 Z398 104),Z4179,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1230,Z5751,Z1230,Z1230⟩,⟨(R u108 Z2201 108),Z6871,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z4798 u8 8),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u91 Z1424 91),Z6116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),Z7092,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3317⟩,⟨⟨Z898,Z5057,Z898,Z898⟩,⟨(R u27 Z1558 27),Z6482,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,(R (R Z7396 u64 64) u128 128),Z2585,Z2585⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z964 91),Z5100,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1628 u64 64),Z6551,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2684 116),Z7537,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z179,Z3859,Z179,Z179⟩,⟨Z1133,Z5457,Z1133,Z1133⟩,⟨(R u101 Z1995 101),Z6745,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,(R (R Z7795 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z524 27),Z4452,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5985,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6949,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u16 Z726 16),(R Z4857 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1501,(R (R Z6168 u64 64) u128 128),Z1501,Z1501⟩,⟨Z2430,Z7139,Z2430,Z2430⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R Z1013 u52 52),Z5147,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6594,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z7647,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨Z1167,Z5537,Z1167,Z1167⟩,⟨(R u57 Z2076 57),Z6800,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u104 Z2901 104)⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4663,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R Z1358 u74 74),Z6022,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2316 101),(R (R Z7000 u64 64) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3155⟩,⟨⟨(R Z775 u80 80),Z4915,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1518,(R (R Z6290 u64 64) u128 128),Z1518,Z1518⟩,⟨Z2511,Z7314,Z2511,Z2511⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1072 85),Z5294,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1789,(R (R Z6672 u64 64) u128 128),Z1789,Z1789⟩,⟨(R Z2776 u38 38),(R (R Z7687 u64 64) u128 128),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4048 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1202,Z5660,Z1202,Z1202⟩,⟨(R u108 Z2145 108),(R (R Z6838 u64 64) u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z668 u69 69),(R Z4765 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z6084,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),Z7058,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z833 1),Z4980,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1538,Z6384,Z1538,Z1538⟩,⟨(R u116 Z2570 116),Z7365,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,Z5370,Z1111,Z1111⟩,⟨(R u101 Z1896 101),Z6717,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2810,Z7757,Z2810,Z2810⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4272,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1238,Z5794,Z1238,Z1238⟩,⟨Z2211,Z6876,Z2211,Z2211⟩,(R u121 Z2980 121)⟩,⟨⟨(R u16 Z686 16),(R Z4807 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1429 91),Z6127,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2386,Z7109,Z2386,Z2386⟩,Z3341⟩,⟨⟨Z906,Z5073,Z906,Z906⟩,⟨(R u27 Z1572 27),(R (R Z6491 u64 64) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7507,Z2594,Z2594⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z5118,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1654 u128 128),(R (R Z6568 u64 64) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2695 116),Z7555,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z191 u100 100),Z3863,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1137,Z5463,Z1137,Z1137⟩,⟨(R u101 Z1999 101),Z6767,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2856,(R (R Z7836 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z544 91),Z4520,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5994,Z1307,Z1307⟩,⟨(R u37 Z2284 37),(R (R Z6958 u64 64) u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u16 Z733 16),(R Z4869 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1505,Z6257,Z1505,Z1505⟩,⟨Z2434,(R (R Z7144 u64 64) u128 128),Z2434,Z2434⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1025 116),Z5174,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1734 u38 38),(R (R Z6599 u64 64) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7655,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z3980 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1177 85),Z5569,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2100 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z618,(R Z4736 u8 8),Z618,Z618⟩,⟨(R u91 Z1378 91),(R (R Z6027 u64 64) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,Z7007,Z2325,Z2325⟩,Z3175⟩,⟨⟨(R u16 Z783 16),Z4930,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1524,Z6354,Z1524,Z1524⟩,⟨(R u121 Z2529 121),Z7334,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3477⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3776,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1086 85),Z5321,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R Z1814 u100 100),Z6682,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2783,(R (R Z7704 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z382,Z4136,Z382,Z382⟩,⟨Z1212,(R Z5713 u100 100),Z1212,Z1212⟩,⟨(R u108 Z2157 108),Z6846,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4770 u8 8),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u27 Z1396 27),Z6096,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z7066,Z2365,Z2365⟩,(R Z3210 u128 128)⟩,⟨⟨(R u65 Z866 65),(R Z5020 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,(R (R Z6398 u64 64) u128 128),Z1543,Z1543⟩,⟨Z2577,Z7383,Z2577,Z2577⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1115,Z5388,Z1115,Z1115⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6725,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2815,(R (R Z7762 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z450 65),Z4328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1243,Z5956,Z1243,Z1243⟩,⟨(R u108 Z2253 108),(R (R Z6883 u64 64) u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z690 10),(R Z4818 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1469 u21 21),Z6145,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2398,(R (R Z7117 u64 64) u128 128),Z2398,Z2398⟩,Z3355⟩,⟨⟨Z910,Z5079,Z910,Z910⟩,⟨(R u91 Z1586 91),Z6509,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2621 116),Z7516,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z933,Z5087,Z933,Z933⟩,⟨(R u91 Z1597 91),(R (R Z6531 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,Z7526,Z2632,Z2632⟩⟩,⟨⟨(R Z163 u8 8),Z3835,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1125 85),Z5432,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1972 37),Z6732,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,Z7784,Z2829,Z2829⟩⟩,⟨⟨(R u10 Z478 10),Z4356,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1252,Z5973,Z1252,Z1252⟩,⟨(R u108 Z2262 108),Z6920,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z717,(R Z4827 u8 8),Z717,Z717⟩,⟨(R u85 Z1481 85),Z6158,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2414,(R (R Z7127 u64 64) u128 128),Z2414,Z2414⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5140,Z989,Z989⟩,⟨Z1659,Z6581,Z1659,Z1659⟩,⟨Z2700,Z7564,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3874,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1147,Z5518,Z1147,Z1147⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),Z6776,(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,⟨(R u116 Z2886 116),(R (R Z7847 u64 64) u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4548,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1344,Z6008,Z1344,Z1344⟩,⟨(R u37 Z2294 37),Z6986,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z765,Z4904,Z765,Z765⟩,⟨Z1511,Z6270,Z1511,Z1511⟩,⟨(R u104 Z2463 104),Z7164,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3443⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3746,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u116 Z1030 116),(R Z5258 u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6662,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2755,Z7675,Z2755,Z2755⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4012 u8 8) u100 100),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1186 85),Z5596,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u10 Z2124 10),Z6827,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2938 121)⟩,⟨⟨Z647,(R Z4753 u8 8),Z647,Z647⟩,⟨(R u91 Z1383 91),Z6054,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R Z7026 u64 64) u128 128),Z2341,Z2341⟩,Z3193⟩,⟨⟨(R u16 Z793 16),Z4944,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1529,Z6366,Z1529,Z1529⟩,⟨Z2551,(R (R Z7352 u64 64) u128 128),Z2551,Z2551⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5340,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6702,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2800 u102 102),(R (R Z7732 u64 64) u128 128),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z391,Z4164,Z391,Z391⟩,⟨(R Z1225 u8 8),Z5745,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2195 u44 44),Z6854,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u10 Z677 10),(R Z4787 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1421 91),Z6113,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u102 102),Z7086,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3260 u128 128)⟩,⟨⟨Z892,Z5033,Z892,Z892⟩,⟨Z1550,Z6469,Z1550,Z1550⟩,⟨(R u116 Z2582 116),Z7390,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R Z5092 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1617,Z6535,Z1617,Z1617⟩,⟨(R u116 Z2678 116),Z7533,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z172,Z3841,Z172,Z172⟩,⟨(R u85 Z1129 85),Z5447,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6738,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2834,Z7789,Z2834,Z2834⟩⟩,⟨⟨(R u10 Z484 10),Z4408,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5981,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6931 u64 64) u128 128),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4847 u8 8),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u85 Z1493 85),(R (R Z6165 u64 64) u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2424,Z7134,Z2424,Z2424⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z5144,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6589,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2714 37),(R (R Z7642 u64 64) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3881,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,Z5530,Z1156,Z1156⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z6795,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,(R u104 Z2895 104)⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z4596,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1355,Z6012,Z1355,Z1355⟩,⟨(R u101 Z2310 101),Z6996,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z772 u80 80),Z4908,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1515,Z6282,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),Z5262,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1773,(R (R Z6669 u64 64) u128 128),Z1773,Z1773⟩,⟨Z2768,Z7680,Z2768,Z2768⟩⟩,⟨⟨Z346,(R Z4028 u8 8),Z346,Z346⟩,⟨Z1194,Z5606,Z1194,Z1194⟩,⟨(R u10 Z2136 10),Z6833,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2942 121)⟩,⟨⟨Z660,(R Z4759 u8 8),Z660,Z660⟩,⟨(R u91 Z1388 91),Z6078,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),(R (R Z7036 u64 64) u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3203⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4969 u100 100),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1534,Z6381,Z1534,Z1534⟩,⟨(R Z2563 u52 52),Z7360,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z5361,Z1108,Z1108⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6709 u64 64) u128 128),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2805 u102 102),Z7739,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z400 u80 80),Z4188,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1231,Z5752,Z1231,Z1231⟩,⟨(R u108 Z2203 108),Z6872,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4800 u8 8),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1425 91),Z6121,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2381 u102 102),Z7093,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3319⟩,⟨⟨Z901,Z5058,Z901,Z901⟩,⟨(R u27 Z1559 27),Z6486,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2586,(R (R Z7397 u64 64) u128 128),Z2586,Z2586⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z5115,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,Z6562,Z1634,Z1634⟩,⟨(R u116 Z2686 116),(R (R Z7538 u64 64) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z184,Z3860,Z184,Z184⟩,⟨Z1134,Z5459,Z1134,Z1134⟩,⟨(R u101 Z1996 101),Z6746,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2853,(R (R Z7796 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z528 27),Z4472,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5986,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z6953,Z2276,Z2276⟩,(R u57 Z3110 57)⟩,⟨⟨(R u16 Z728 16),(R (R Z4862 u8 8) u100 100),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1502,Z6237,Z1502,Z1502⟩,⟨Z2431,Z7140,Z2431,Z2431⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u52 52),(R Z5153 u100 100),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7649,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z290,Z3938,Z290,Z290⟩,⟨Z1168,Z5540,Z1168,Z1168⟩,⟨Z2086,Z6801,Z2086,Z2086⟩,(R u116 (R u104 Z2904 104) 116)⟩,⟨⟨(R u108 Z600 108),Z4717,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1362 27),Z6024,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2317 101),Z7003,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3158⟩,⟨⟨(R u16 Z778 16),Z4918,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1519,(R (R Z6291 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z7315,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3471⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3763,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1077 85),Z5297,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1791,Z6678,Z1791,Z1791⟩,⟨(R Z2777 u38 38),Z7688,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z350 u69 69),Z4052,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1206,Z5661,Z1206,Z1206⟩,⟨Z2148,Z6839,Z2148,Z2148⟩,Z2946⟩,⟨⟨(R Z669 u69 69),(R Z4766 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z6090,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2355 u38 38),Z7059,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z840 1),Z4991,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1539,Z6390,Z1539,Z1539⟩,⟨(R u116 Z2571 116),Z7367,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,Z5371,Z1112,Z1112⟩,⟨(R u101 Z1898 101),Z6719,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2811,(R (R Z7758 u64 64) u128 128),Z2811,Z2811⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4300,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1239,Z5890,Z1239,Z1239⟩,⟨Z2222,(R (R Z6877 u64 64) u128 128),Z2222,Z2222⟩,(R u121 Z2981 121)⟩,⟨⟨(R u16 Z687 16),(R Z4813 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1447,Z6128,Z1447,Z1447⟩,⟨Z2388,Z7112,Z2388,Z2388⟩,Z3351⟩,⟨⟨Z907,Z5075,Z907,Z907⟩,⟨(R u91 Z1580 91),(R (R Z6492 u64 64) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z7509,Z2606,Z2606⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5121,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6577,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7556 u64 64) u128 128),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z192 u100 100),Z3864,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1138,(R Z5469 u100 100),Z1138,Z1138⟩,⟨(R u101 Z2000 101),Z6769,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2857,Z7840,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z546 91),Z4528,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u10 Z1319 10),Z5995,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2285 37),Z6971,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u16 Z734 16),(R Z4874 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1506,Z6258,Z1506,Z1506⟩,⟨Z2435,Z7158,Z2435,Z2435⟩,Z3415⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3741,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1026,Z5188,Z1026,Z1026⟩,⟨(R Z1735 u38 38),(R (R Z6600 u64 64) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7657,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z3987 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1178 85),Z5578,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),Z6820,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z639,(R Z4738 u8 8),Z639,Z639⟩,⟨(R u91 Z1379 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R (R Z7008 u64 64) u128 128),Z2329,Z2329⟩,Z3178⟩,⟨⟨(R u16 Z784 16),Z4932,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1525,Z6357,Z1525,Z1525⟩,⟨Z2537,Z7337,Z2537,Z2537⟩,Z3479⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3780,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5327,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1817,Z6683,Z1817,Z1817⟩,⟨Z2790,Z7721,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z383 104),Z4147,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1214,Z5718,Z1214,Z1214⟩,⟨(R Z2168 u74 74),(R (R Z6847 u64 64) u128 128),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u16 Z673 16),(R Z4773 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1398 27),(R (R Z6098 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R (R Z7067 u64 64) u128 128),Z2367,Z2367⟩,Z3211⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5022,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1545,(R (R Z6400 u64 64) u128 128),Z1545,Z1545⟩,⟨(R u116 Z2578 116),Z7385,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3546⟩⟩,⟨⟨⟨Z149,Z3824,Z149,Z149⟩,⟨(R Z1117 u21 21),Z5400,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1958,Z6726,Z1958,Z1958⟩,⟨Z2821,Z7766,Z2821,Z2821⟩⟩,⟨⟨(R Z455 u74 74),(R Z4332 u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1247,Z5958,Z1247,Z1247⟩,⟨(R u108 Z2255 108),Z6895,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z691,(R Z4820 u8 8),Z691,Z691⟩,⟨Z1470,Z6146,Z1470,Z1470⟩,⟨Z2403,Z7118,Z2403,Z2403⟩,Z3357⟩,⟨⟨Z921,Z5081,Z921,Z921⟩,⟨(R u91 Z1590 91),Z6512,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2623 116),Z7519,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z5089,Z934,Z934⟩,⟨(R u91 Z1598 91),(R (R Z6532 u64 64) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z7528,Z2646,Z2646⟩⟩,⟨⟨(R Z164 u8 8),Z3837,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1126 85),Z5436,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1973 37),Z6734,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,Z7785,Z2830,Z2830⟩⟩,⟨⟨(R u10 Z480 10),Z4364,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1253,Z5974,Z1253,Z1253⟩,⟨(R u108 Z2265 108),Z6922,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4829 u8 8),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u85 Z1482 85),Z6162,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2418,Z7128,Z2418,Z2418⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,Z5141,Z995,Z995⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6582,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),(R (R Z7565 u64 64) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1148,Z5519,Z1148,Z1148⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z6777,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨(R u104 Z2888 104),(R (R Z7848 u64 64) u128 128),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z557 91),Z4552,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1348,Z6009,Z1348,Z1348⟩,⟨Z2299,Z6989,Z2299,Z2299⟩,(R u121 Z3138 121)⟩,⟨⟨Z766,Z4905,Z766,Z766⟩,⟨Z1512,Z6271,Z1512,Z1512⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7165,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),Z5259,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6664,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2758,Z7676,Z2758,Z2758⟩⟩,⟨⟨Z326,(R Z4016 u8 8),Z326,Z326⟩,⟨(R u85 Z1188 85),Z5601,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u10 Z2126 10),(R (R Z6828 u64 64) u128 128),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z2939 121)⟩,⟨⟨Z648,(R Z4755 u8 8),Z648,Z648⟩,⟨(R u91 Z1384 91),Z6058,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z7028,Z2342,Z2342⟩,Z3194⟩,⟨⟨(R u16 Z796 16),Z4953,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1530,Z6377,Z1530,Z1530⟩,⟨Z2558,Z7353,Z2558,Z2558⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5341,Z1095,Z1095⟩,⟨(R u37 Z1881 37),(R (R Z6705 u64 64) u128 128),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2802 u102 102),Z7735,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u104 Z392 104),Z4172,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1226 u8 8),Z5746,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2197 108),(R (R Z6855 u64 64) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z678 10),(R Z4788 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1422 91),Z6114,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u102 102),Z7089,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3262 u128 128)⟩,⟨⟨Z896,Z5034,Z896,Z896⟩,⟨Z1552,Z6473,Z1552,Z1552⟩,⟨(R u116 Z2583 116),(R (R Z7391 u64 64) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z951 27),Z5096,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u16 Z1620 16),Z6549,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u116 Z2680 116),Z7534,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z173,Z3854,Z173,Z173⟩,⟨(R u85 Z1130 85),Z5452,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6742,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2839,(R (R Z7790 u64 64) u128 128),Z2839,Z2839⟩⟩,⟨⟨(R u10 Z485 10),Z4428,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5982,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2272 108),Z6947,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z724,(R (R Z4849 u8 8) u100 100),Z724,Z724⟩,⟨Z1496,(R (R Z6166 u64 64) u128 128),Z1496,Z1496⟩,⟨Z2427,Z7135,Z2427,Z2427⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1011 u52 52),Z5145,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6590,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2729 101),Z7643,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3882,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1157,Z5533,Z1157,Z1157⟩,⟨(R u57 Z2067 57),Z6796,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u116 (R u104 Z2897 104) 116)⟩,⟨⟨(R u16 Z570 16),Z4616,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1356 u74 74),Z6018,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2311 101),Z6998,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z773 u80 80),Z4910,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1516,Z6286,Z1516,Z1516⟩,⟨(R u57 Z2493 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5267,Z1036,Z1036⟩,⟨Z1787,(R (R Z6670 u64 64) u128 128),Z1787,Z1787⟩,⟨Z2771,(R (R Z7681 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z347 u69 69),(R Z4032 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1199,Z5607,Z1199,Z1199⟩,⟨(R u10 Z2137 10),Z6834,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z665 u69 69),(R Z4761 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z6080,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z7054,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3204⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4973,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1535,Z6382,Z1535,Z1535⟩,⟨(R Z2565 u52 52),(R (R Z7361 u64 64) u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1109,Z5364,Z1109,Z1109⟩,⟨(R u101 Z1894 101),(R (R Z6710 u64 64) u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,(R (R Z7740 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1233,(R Z5771 u100 100),Z1233,Z1233⟩,⟨(R u108 Z2205 108),(R (R Z6873 u64 64) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4801 u8 8),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1426 91),Z6125,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,(R (R Z7094 u64 64) u128 128),Z2382,Z2382⟩,Z3321⟩,⟨⟨Z904,Z5062,Z904,Z904⟩,⟨(R u27 Z1560 27),(R (R Z6489 u64 64) u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2587,Z7502,Z2587,Z2587⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z5116,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,(R (R Z6566 u64 64) u128 128),Z1643,Z1643⟩,⟨(R u116 Z2691 116),Z7552,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3861,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1135,Z5460,Z1135,Z1135⟩,⟨(R u101 Z1997 101),(R (R Z6747 u64 64) u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2854,Z7834,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z531 27),Z4480,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5990,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2278 37),Z6954,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u16 Z729 16),(R (R Z4864 u8 8) u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1503,Z6245,Z1503,Z1503⟩,⟨Z2432,Z7142,Z2432,Z2432⟩,Z3390⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3722,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u116 Z1019 116),Z5161,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1712,(R (R Z6597 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u101 Z2738 101),(R (R Z7651 u64 64) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z3976 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1175 85),(R Z5547 u100 100),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),Z6803,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u108 Z611 108),(R Z4733 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1368 27),(R (R Z6025 u64 64) u128 128),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),Z7004,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3166⟩,⟨⟨(R u16 Z780 16),Z4919,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1520,(R (R Z6292 u64 64) u128 128),Z1520,Z1520⟩,⟨(R u121 Z2519 121),Z7317,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨(R u85 Z1079 85),Z5314,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1812 u100 100),Z6679,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2778 u38 38),(R (R Z7696 u64 64) u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1208,Z5662,Z1208,Z1208⟩,⟨(R u108 Z2154 108),Z6842,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z670 u69 69),(R Z4768 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z6092,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2356,Z7062,Z2356,Z2356⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z852 u21 21),Z5005,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1540,Z6392,Z1540,Z1540⟩,⟨Z2573,Z7368,Z2573,Z2573⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,Z5372,Z1113,Z1113⟩,⟨(R u101 Z1899 101),Z6720,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2812,Z7760,Z2812,Z2812⟩⟩,⟨⟨(R u1 Z421 1),Z4303,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1240,Z5910,Z1240,Z1240⟩,⟨(R u108 Z2250 108),Z6881,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z688 10),(R Z4814 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1450,Z6130,Z1450,Z1450⟩,⟨Z2390,Z7113,Z2390,Z2390⟩,Z3352⟩,⟨⟨Z908,Z5076,Z908,Z908⟩,⟨(R u91 Z1584 91),Z6494,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2616 u52 52),(R (R Z7511 u64 64) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5127,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6578,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7558,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R Z193 u100 100),Z3866,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1139,(R Z5471 u100 100),Z1139,Z1139⟩,⟨(R u104 Z2046 104),Z6770,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨Z2858,(R (R Z7841 u64 64) u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u10 Z1321 10),Z6005,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u37 Z2287 37),Z6972,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3124 57)⟩,⟨⟨Z739,(R Z4887 u8 8),Z739,Z739⟩,⟨Z1507,Z6259,Z1507,Z1507⟩,⟨(R u16 Z2439 16),Z7160,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z5193,Z1027,Z1027⟩,⟨Z1736,Z6653,Z1736,Z1736⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7658,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z300,(R Z3992 u8 8),Z300,Z300⟩,⟨Z1181,Z5579,Z1181,Z1181⟩,⟨Z2112,Z6823,Z2112,Z2112⟩,(R u121 Z2933 121)⟩,⟨⟨Z640,(R Z4740 u8 8),Z640,Z640⟩,⟨(R u91 Z1380 91),Z6030,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,Z7022,Z2332,Z2332⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z787 16),Z4933,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1526,Z6358,Z1526,Z1526⟩,⟨Z2541,Z7340,Z2541,Z2541⟩,Z3483⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5329,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1822,Z6684,Z1822,Z1822⟩,⟨Z2792,(R (R Z7722 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z385,Z4148,Z385,Z385⟩,⟨Z1219,Z5721,Z1219,Z1219⟩,⟨Z2170,Z6850,Z2170,Z2170⟩,(R u57 Z2951 57)⟩,⟨⟨(R u16 Z674 16),(R (R Z4774 u8 8) u100 100),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1399 27),(R (R Z6100 u64 64) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z7083,Z2368,Z2368⟩,(R Z3234 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5025,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1546,Z6449,Z1546,Z1546⟩,⟨(R u116 Z2579 116),Z7386,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3548⟩⟩,⟨⟨⟨Z151,Z3825,Z151,Z151⟩,⟨(R u85 Z1122 85),Z5401,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1969 37),Z6728,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,(R (R Z7767 u64 64) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z469 10),Z4336,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1249,Z5965,Z1249,Z1249⟩,⟨(R u108 Z2256 108),Z6896,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z705,(R Z4821 u8 8),Z705,Z705⟩,⟨(R Z1473 u21 21),Z6148,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2404,Z7119,Z2404,Z2404⟩,Z3359⟩,⟨⟨Z930,Z5082,Z930,Z930⟩,⟨(R u91 Z1591 91),Z6526,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2626 116),(R (R Z7521 u64 64) u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5090,Z935,Z935⟩,⟨Z1606,Z6533,Z1606,Z1606⟩,⟨(R u116 Z2674 116),Z7529,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3839,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1127 85),Z5441,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1974 37),Z6736,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2831,(R (R Z7786 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u10 Z481 10),Z4380,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1254,Z5975,Z1254,Z1254⟩,⟨(R u108 Z2268 108),Z6926,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4836 u8 8),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1483,Z6163,Z1483,Z1483⟩,⟨Z2420,Z7131,Z2420,Z2420⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z5142,Z1000,Z1000⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6583,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2706 37),(R (R Z7566 u64 64) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3878,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1154,Z5521,Z1154,Z1154⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),(R (R Z6778 u64 64) u128 128),(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R (R Z7852 u64 64) u128 128),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨Z560,(R Z4564 u100 100),Z560,Z560⟩,⟨Z1351,Z6010,Z1351,Z1351⟩,⟨(R u101 Z2304 101),(R (R Z6991 u64 64) u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z770,Z4906,Z770,Z770⟩,⟨Z1513,Z6274,Z1513,Z1513⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z7166 u64 64) u128 128),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1033 116),Z5260,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1762 u100 100),Z6666,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,(R (R Z7677 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z334,(R Z4020 u8 8),Z334,Z334⟩,⟨(R u85 Z1189 85),Z5602,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2134,Z6829,Z2134,Z2134⟩,(R u121 Z2940 121)⟩,⟨⟨Z650,(R Z4757 u8 8),Z650,Z650⟩,⟨(R u91 Z1385 91),Z6062,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,(R (R Z7030 u64 64) u128 128),Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4955,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1532,Z6378,Z1532,Z1532⟩,⟨Z2560,Z7356,Z2560,Z2560⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1106,Z5350,Z1106,Z1106⟩,⟨(R u37 Z1882 37),(R (R Z6706 u64 64) u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2803 u102 102),Z7736,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u104 Z395 104),Z4176,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1227 u8 8),Z5749,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2198 108),Z6869,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z680,(R Z4793 u8 8),Z680,Z680⟩,⟨(R u91 Z1423 91),Z6115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2379 u102 102),Z7090,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3263⟩,⟨⟨Z897,Z5055,Z897,Z897⟩,⟨(R u27 Z1554 27),Z6475,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2584,Z7395,Z2584,Z2584⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z5098,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u16 Z1623 16),Z6550,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u116 Z2682 116),Z7536,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z178,Z3858,Z178,Z178⟩,⟨(R u85 Z1131 85),(R Z5454 u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6743,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2840,Z7794,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z522 27),Z4436,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5984,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6948,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3105⟩,⟨⟨(R u16 Z725 16),(R Z4850 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1500,(R (R Z6167 u64 64) u128 128),Z1500,Z1500⟩,⟨Z2429,(R (R Z7136 u64 64) u128 128),Z2429,Z2429⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1012 u52 52),Z5146,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6591,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),Z7646,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z284,Z3883,Z284,Z284⟩,⟨Z1158,Z5536,Z1158,Z1158⟩,⟨(R u57 Z2074 57),Z6797,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4660,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R Z1357 u74 74),Z6020,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2313 101),Z6999,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z774 u80 80),Z4914,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1517,Z6288,Z1517,Z1517⟩,⟨(R u57 Z2497 57),Z7311,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1070 85),Z5293,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1788,(R (R Z6671 u64 64) u128 128),Z1788,Z1788⟩,⟨(R Z2774 u38 38),(R (R Z7686 u64 64) u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4036 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1201,(R Z5613 u100 100),Z1201,Z1201⟩,⟨(R u108 Z2144 108),Z6837,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z666 u69 69),(R Z4762 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z6082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),Z7056,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3205 u128 128)⟩,⟨⟨Z830,Z4976,Z830,Z830⟩,⟨Z1536,Z6383,Z1536,Z1536⟩,⟨(R u116 Z2568 116),Z7364,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,Z5368,Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z6715,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2808,Z7754,Z2808,Z2808⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4228,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1234,(R Z5784 u100 100),Z1234,Z1234⟩,⟨Z2207,Z6875,Z2207,Z2207⟩,(R u121 Z2979 121)⟩,⟨⟨(R u16 Z685 16),(R (R Z4803 u8 8) u100 100),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1428 91),Z6126,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2385,Z7108,Z2385,Z2385⟩,Z3322⟩,⟨⟨Z905,Z5066,Z905,Z905⟩,⟨(R u27 Z1566 27),(R (R Z6490 u64 64) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2592,Z7506,Z2592,Z2592⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),(R Z5117 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1653 u80 80),(R (R Z6567 u64 64) u128 128),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7554,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3862,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1136,Z5462,Z1136,Z1136⟩,⟨(R u101 Z1998 101),Z6765,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z7835,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z541 91),(R Z4516 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5993,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2281 37),Z6956,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u16 Z732 16),(R (R Z4866 u8 8) u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1504,Z6249,Z1504,Z1504⟩,⟨Z2433,Z7143,Z2433,Z2433⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1022 116),Z5172,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1726,(R (R Z6598 u64 64) u128 128),Z1726,Z1726⟩,⟨(R u101 Z2740 101),Z7654,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z3979 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1176 85),Z5566,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2096 121),Z6804,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4735 u8 8),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1377 27),(R (R Z6026 u64 64) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z7006,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3167⟩,⟨⟨(R u16 Z781 16),Z4926,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1521,Z6353,Z1521,Z1521⟩,⟨(R u121 Z2525 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3775,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1083 85),(R Z5317 u100 100),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1813 u100 100),Z6680,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2779 u38 38),Z7703,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,⟨Z1210,(R Z5710 u100 100),Z1210,Z1210⟩,⟨(R u108 Z2155 108),Z6843,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z671,(R Z4769 u8 8),Z671,Z671⟩,⟨(R u27 Z1395 27),Z6094,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2359,Z7065,Z2359,Z2359⟩,Z3209⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5017 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1542,Z6394,Z1542,Z1542⟩,⟨Z2574,(R (R Z7369 u64 64) u128 128),Z2574,Z2574⟩,Z3528⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,⟨Z1114,Z5383,Z1114,Z1114⟩,⟨(R u101 Z1901 101),Z6722,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,Z7761,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z424 1),Z4320,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1241,Z5954,Z1241,Z1241⟩,⟨(R u108 Z2252 108),(R (R Z6882 u64 64) u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z689 10),(R Z4815 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1457,Z6134,Z1457,Z1457⟩,⟨Z2392,Z7116,Z2392,Z2392⟩,Z3353⟩,⟨⟨Z909,Z5077,Z909,Z909⟩,⟨(R u91 Z1585 91),Z6497,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2618 u52 52),Z7513,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R Z5138 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6579,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7559,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3868,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z5509,Z1140,Z1140⟩,⟨(R u104 Z2047 104),Z6773,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨Z2859,(R (R Z7842 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z550 91),Z4536,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u10 Z1324 10),Z6006,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2290 37),Z6976,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z750,(R Z4889 u8 8),Z750,Z750⟩,⟨Z1508,Z6260,Z1508,Z1508⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z7161,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3743,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1028 116),Z5211,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1737 u38 38),Z6654,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,(R (R Z7659 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z322 u8 8),(R Z3995 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1183,Z5584,Z1183,Z1183⟩,⟨Z2117,Z6824,Z2117,Z2117⟩,(R u121 Z2934 121)⟩,⟨⟨Z642,(R Z4751 u8 8),Z642,Z642⟩,⟨(R u91 Z1381 91),Z6038,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2335,Z7024,Z2335,Z2335⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z789 16),Z4936,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1527,Z6362,Z1527,Z1527⟩,⟨Z2547,Z7341,Z2547,Z2547⟩,Z3486⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5337,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6686 u64 64) u128 128),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2794,(R (R Z7726 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u104 Z386 104),Z4156,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1222 u8 8),Z5734,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2193 u44 44),Z6851,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u16 Z675 16),(R Z4784 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1401 27),Z6105,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z7084,Z2371,Z2371⟩,(R Z3258 u128 128)⟩,⟨⟨Z883,Z5027,Z883,Z883⟩,⟨Z1548,Z6454,Z1548,Z1548⟩,⟨(R u116 Z2580 116),(R (R Z7387 u64 64) u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3550⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨(R u85 Z1123 85),Z5420,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1970 37),Z6729,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2827,(R (R Z7768 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u10 Z472 10),Z4344,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1250,Z5966,Z1250,Z1250⟩,⟨(R u108 Z2259 108),(R (R Z6900 u64 64) u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z706,(R Z4825 u8 8),Z706,Z706⟩,⟨(R u85 Z1475 85),Z6150,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2406,Z7122,Z2406,Z2406⟩,Z3372⟩,⟨⟨Z931,Z5085,Z931,Z931⟩,⟨(R u91 Z1592 91),(R (R Z6529 u64 64) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2627 116),Z7522,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32064 ok32064)
