import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s26450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530995081268) (lf 57349) (lf 57349)) (node (lf 1126004373065261234) (lf 9372062974519473537064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321745) (lf 108857020432392) (lf 6510321745) (lf 6510321745)) (node (lf 140204578824415) (lf 8707908159957497610334) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 954848893111255172) (lf 139654084452478) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 17248559293) (lf 138554572865660) (lf 17248559293) (lf 17248559293)) (node (lf 57731273498665) (lf 120952453726220) (lf 57731273498665) (lf 57731273498665)) (lf 3440927)) (node (node (lf 12953313437) (lf 6641584557038233780252) (lf 12953313437) (lf 12953313437)) (node (lf 6375989319) (lf 130853897093132) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 891820483057057840) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3277149)) (node (node (lf 130854635823270) (lf 1135039058096914462) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853203) (lf 122057803939920) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 8707755023276515573828) (lf 2023639) (lf 2023639)) (lf 878294296783290396))) (node (node (node (lf 873787397950718084) (lf 1008913531800387648) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106115557187757) (lf 1135012670757371968) (lf 106115557187757) (lf 106115557187757)) (node (lf 8634112179769926238370) (lf 1153042459476590600) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889394241)) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 1117024664419237990) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899561) (lf 1153049056546455564) (lf 136904835899561) (lf 136904835899561)) (lf 3309873)) (node (node (lf 1843393) (lf 1008900885000749084) (lf 1843393) (lf 1843393)) (node (lf 6107619411) (lf 120954265763888) (lf 6107619411) (lf 6107619411)) (node (lf 9372022478413690945710) (lf 122052099571760) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3211625)) (node (node (lf 11363716799950966136882) (lf 6641611585233067819048) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441861204) (lf 999920071542030428) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 8781650085962545086532) (lf 16980599019) (lf 16980599019)) (lf 1008913529518686238))) (node (node (node (lf 13355901063) (lf 139651400097918) (lf 13355901063) (lf 13355901063)) (node (lf 9298023808194401632412) (lf 1144052855360962684) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474425541) (lf 107756703318028) (lf 128108474425541) (lf 128108474425541)) (lf 141304224686273)) (node (node (lf 981886983952621714) (lf 8412526029114077249560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8486466157489704943750) (lf 135802839924744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 8560136011600552755226) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 15503515811) (lf 8412724189696705167388) (lf 15503515811) (lf 15503515811)) (node (lf 14832804037) (lf 1071960077420576828) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 1071986461069115440) (lf 2056419) (lf 2056419)) (lf 3539315)) (node (node (lf 2023615) (lf 9150422822457658785832) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 84667764260872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658419804) (lf 8707863110767084290118) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1026927928699289640))) (node (node (node (lf 113261375897734) (lf 131956429316192) (lf 113261375897734) (lf 113261375897734)) (node (lf 12819325103) (lf 8486511182484352008250) (lf 12819325103) (lf 12819325103)) (node (lf 108203214755541699262988326) (lf 1153024867290284044) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178761)) (node (node (lf 14832607389) (lf 9150548914451132366872) (lf 14832607389) (lf 14832607389)) (node (lf 1925325) (lf 108856349188108) (lf 1925325) (lf 1925325)) (node (lf 139104396091565) (lf 1071941381092147226) (lf 139104396091565) (lf 139104396091565)) (lf 3293511)) (node (node (lf 7181131823) (lf 9150341752166807830558) (lf 7181131823) (lf 7181131823)) (node (lf 5839167513) (lf 1153029268759904324) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 1044938474622943292) (lf 16712114389) (lf 16712114389)) (lf 3408255)) (node (node (lf 16711622837) (lf 9150539916047970631720) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 140746078683144) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 1071978764487606352) (lf 139104664395965) (lf 139104664395965)) (lf 126456924831846)))) (node (node (node (node (lf 548871) (lf 1144021519816441908) (lf 548871) (lf 548871)) (node (lf 1548349) (lf 864790096044884020) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 1071965570347876360) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099733975230) (lf 9445804944504986124382) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 954862087519273092) (lf 6198808653873847435288) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 581699) (lf 1080987070099095636) (lf 581699) (lf 581699)) (node (lf 1621361843598295080) (lf 130849266335756) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3227941)) (node (node (lf 15100797081) (lf 7822176177757792567324) (lf 15100797081) (lf 15100797081)) (node (lf 16040714439) (lf 882803943590625306) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 1044942872669356080) (lf 132507192058031) (lf 132507192058031)) (lf 3277151)) (node (node (lf 167129056133160) (lf 837764099965665320) (lf 167129056133160) (lf 167129056133160)) (node (lf 16846151899) (lf 129749620490291) (lf 16846151899) (lf 16846151899)) (node (lf 141303956185273) (lf 999906875724660804) (lf 141303956185273) (lf 141303956185273)) (lf 954870333855924252))) (node (node (node (lf 4630585349) (lf 1116999922857476160) (lf 4630585349) (lf 4630585349)) (node (lf 106115557138589) (lf 136352865026168) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693667) (lf 1062977062656868360) (lf 7315693667) (lf 7315693667)) (lf 14167680482238152835136)) (node (node (lf 32437673631771) (lf 9150341748868272947224) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670170696942895236) (lf 1144052859924365436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789159081) (lf 846761396367917082) (lf 132506789159081) (lf 132506789159081)) (lf 3506485)) (node (node (lf 160532187643908) (lf 6862999529118679597084) (lf 160532187643908) (lf 160532187643908)) (node (lf 14698602707) (lf 140749501890608) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 140746078945328) (lf 141303419347177) (lf 141303419347177)) (lf 3244397)) (node (node (lf 516153) (lf 9150368779262130241576) (lf 516153) (lf 516153)) (node (lf 12839492372788973043740) (lf 103358119641096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816731) (lf 990900775847329862) (lf 17114816731) (lf 17114816731)) (lf 1144021518340046878))) (node (node (node (lf 1188972292462395396) (lf 131955624009812) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362592303) (lf 8486511175887282241582) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644037) (lf 122052099309580) (lf 134705812644037) (lf 134705812644037)) (lf 141303419248833)) (node (node (lf 51131384569883) (lf 8412553050711841521688) (lf 51131384569883) (lf 51131384569883)) (node (lf 127556839325892) (lf 16576544776) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478821) (lf 8191237158922709663770) (lf 68726792478821) (lf 68726792478821)) (lf 3506497)) (node (node (lf 8486285992611741450374) (lf 9298167905236374257692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 107760126132292) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8560172059089269456956) (lf 1859763) (lf 1859763)) (lf 3424633)) (node (node (lf 1515577) (lf 7822284270745919422504) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 1062934181702746120) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768237) (lf 8781695123058330501190) (lf 141304224768237) (lf 141304224768237)) (lf 1116985074618228776))) (node (node (node (lf 1269907) (lf 1035953271707844708) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 131954818678848) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 999906875724562444) (lf 131407277777095) (lf 131407277777095)) (lf 3326217)) (node (node (lf 1288081174635470870) (lf 9150593950447406153752) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1794243) (lf 5369126924) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 8781641055673546145818) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244363)) (node (node (lf 19999309882) (lf 6862999530218191224862) (lf 19999309882) (lf 19999309882)) (node (lf 8120967253) (lf 135802974240838) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 8560280145480326545468) (lf 16980549813) (lf 16980549813)) (lf 878287699444989976)) (node (node (lf 12416524441) (lf 8412724196293774934056) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 999902477677985800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345000124) (lf 1153049056546455632) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 138551552737404)))) (node (node (node (node (lf 1204357) (lf 131953878130746) (lf 1204357) (lf 1204357)) (node (lf 33539064504349) (lf 864793394579767354) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 127550328799240) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401)) (node (node (lf 5838675991) (lf 8486204919017992585240) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 1144046261109768278) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 1062970465587003404) (lf 136905372803303) (lf 136905372803303)) (lf 3195179)) (node (node (lf 12953297049) (lf 9150341751067296202780) (lf 12953297049) (lf 12953297049)) (node (lf 1958095) (lf 103366105989168) (lf 1958095) (lf 1958095)) (node (lf 140203773485231) (lf 108857020432432) (lf 140203773485231) (lf 140203773485231)) (lf 3457381)) (node (node (lf 1466419) (lf 963864889532268584) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 130849266335795) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 1153029265336959044) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 131951864864796))) (node (node (node (lf 1613957) (lf 117661167542358) (lf 1613957) (lf 1613957)) (node (lf 139101174472861) (lf 1117010366875762774) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 84665616777228) (lf 7315726437) (lf 7315726437)) (lf 141304358969585)) (node (node (lf 10404369013426501156891) (lf 954857689203769368) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12027664488512300269574) (lf 7986053128) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 990876586591256602) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 3154452519) (lf 8486313007608072929308) (lf 3154452519) (lf 3154452519)) (node (lf 1744981) (lf 103359462211635) (lf 1744981) (lf 1744981)) (node (lf 140753663525096) (lf 1071977664975962160) (lf 140753663525096) (lf 140753663525096)) (lf 3162479)) (node (node (lf 1564857) (lf 7084360464600666636328) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 120952453169160) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 1071965570347958342) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 878304193193394216))) (node (node (node (lf 147336437276676) (lf 1035945575126450262) (lf 147336437276676) (lf 147336437276676)) (node (lf 8523341883) (lf 900822192135553076) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040516) (lf 140746078683148) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 9482770504547611443392)) (node (node (lf 1286299) (lf 963880281621315608) (lf 1286299) (lf 1286299)) (node (lf 745551) (lf 129754385448968) (lf 745551) (lf 745551)) (node (lf 200119438647396) (lf 8117459189826991996954) (lf 200119438647396) (lf 200119438647396)) (lf 3195205)) (node (node (lf 7046832169) (lf 9298194926834138529820) (lf 7046832169) (lf 7046832169)) (node (lf 122609976533143) (lf 999906881429028932) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 8117459208518689669180) (lf 8121131109) (lf 8121131109)) (lf 3219847)) (node (node (lf 4362543145) (lf 9371810772940340330536) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 107756703318024) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 9445804931310846591046) (lf 139105067049149) (lf 139105067049149)) (lf 1144021519011135528))) (node (node (node (lf 14295441555) (lf 1144039662764933220) (lf 14295441555) (lf 14295441555)) (node (lf 35738222010417) (lf 1144046259633373248) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407143297191) (lf 1153029265336860684) (lf 131407143297191) (lf 131407143297191)) (lf 3260685)) (node (node (lf 14966579355) (lf 9150620972045170425880) (lf 14966579355) (lf 14966579355)) (node (lf 14832738501) (lf 120958292295692) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 8781713113267584204826) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244369)) (node (node (lf 15839232173) (lf 9297969747952281223198) (lf 15839232173) (lf 15839232173)) (node (lf 1549304248956272724) (lf 1044943977214443590) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9298276040562678857908) (lf 9445732868219250393148) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 878307490654584856)) (node (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 891820483057057800) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2089087) (lf 8560289170271767347292) (lf 2089087) (lf 2089087)) (lf 1008913530592428078)))) (node (node (node (node (lf 1597575) (lf 1144021520219095098) (lf 1597575) (lf 1597575)) (node (lf 68723839311925) (lf 1135009372222488634) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 999920069864292360) (lf 15369789603) (lf 15369789603)) (lf 70927023808577)) (node (node (lf 14429642899) (lf 8412426949922274918424) (lf 14429642899) (lf 14429642899)) (node (lf 1459221259480481796) (lf 1144046261780856928) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 1062971565098647564) (lf 136905372803301) (lf 136905372803301)) (lf 3178801)) (node (node (lf 15101075613) (lf 837764099160358940) (lf 15101075613) (lf 15101075613)) (node (lf 184724396580942) (lf 108863664209968) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 1062958370958917680) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424615)) (node (node (lf 1532083) (lf 131952939434024) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 140749501890640) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615707) (lf 8781641078763290329156) (lf 8389615707) (lf 8389615707)) (lf 1144021518205829148))) (node (node (node (lf 4764803079) (lf 16107765827) (lf 4764803079) (lf 4764803079)) (node (lf 139100905906333) (lf 1144037462198173792) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 999883785980035084) (lf 7315693637) (lf 7315693637)) (lf 141304224751857)) (node (node (lf 837756402579759250) (lf 1135001674298916888) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 127008023044231) (lf 12012879880) (lf 127008023044231) (lf 127008023044231)) (node (lf 876643) (lf 1153006175592513562) (lf 876643) (lf 876643)) (lf 3359035)) (node (node (lf 11745435815) (lf 8265006121918684200988) (lf 11745435815) (lf 11745435815)) (node (lf 121510330785989) (lf 990895284127760444) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 1071978764487606320) (lf 2007251) (lf 2007251)) (lf 3342703)) (node (node (lf 1466535) (lf 9297969753449839362088) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 130849265778696) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 8707854103567829532742) (lf 70926889492573) (lf 70926889492573)) (lf 954870334661230632))) (node (node (node (lf 1433735) (lf 1144031966183538774) (lf 1433735) (lf 1433735)) (node (lf 12953575611) (lf 9150620987438333214772) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 999902477677985804) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 14832345243) (lf 7896161310237346398232) (lf 14832345243) (lf 14832345243)) (node (lf 1486246157188972610) (lf 12012879884) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639725) (lf 990876586591518746) (lf 139104127639725) (lf 139104127639725)) (lf 3342661)) (node (node (lf 127555698237606) (lf 9372062967922403770396) (lf 127555698237606) (lf 127555698237606)) (node (lf 1108007568553853078) (lf 1112516664463523908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 8781541995173441486908) (lf 8389566517) (lf 8389566517)) (lf 3473789)) (node (node (lf 8120639513) (lf 131954818482216) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862875) (lf 122052099309576) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 1071977664975962192) (lf 141304224653501) (lf 141304224653501)) (lf 107215270019136))) (node (node (node (lf 14295441541) (lf 1144040762276560998) (lf 14295441541) (lf 14295441541)) (node (lf 11806492703664705601592) (lf 131956429357152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1044943972181000204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195163)) (node (node (lf 14966841503) (lf 6862900449926877265948) (lf 14966841503) (lf 14966841503)) (node (lf 1695823) (lf 129749620252684) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 990895278289027120) (lf 69826438291503) (lf 69826438291503)) (lf 3162451)) (node (node (lf 4228259887) (lf 1080987066475216926) (lf 4228259887) (lf 4228259887)) (node (lf 6241869851) (lf 1153030368271532102) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 891820483728162884) (lf 974935) (lf 974935)) (lf 1035935126880305176)) (node (node (lf 94905178124558541550665754) (lf 1080990365681238056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 1044942872669356040) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 8781695135152958406748) (lf 141304358985951) (lf 141304358985951)) (lf 1144021519413788718))))) (node (node (node (node (node (lf 155653) (lf 131954483036212) (lf 155653) (lf 155653)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838173) (lf 990900775847247880) (lf 8657838173) (lf 8657838173)) (node (lf 140203773386943) (lf 8781695136252470034526) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954862087519273106) (lf 1135043458626453624) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 17248559289) (lf 139654084493438) (lf 17248559289) (lf 17248559289)) (node (lf 66527500754985) (lf 122052099571724) (lf 66527500754985) (lf 66527500754985)) (lf 3490079)) (node (node (lf 15100797085) (lf 6862945485923151052828) (lf 15100797085) (lf 15100797085)) (node (lf 7449731143) (lf 98416625844250) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 107757508788272) (lf 140203907735787) (lf 140203907735787)) (lf 3342685)) (node (node (lf 35737416622121) (lf 1144046257351671838) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 122053777408080) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 8781541999571487998020) (lf 2039929) (lf 2039929)) (lf 878300893853155356))) (node (node (node (lf 1089541) (lf 1026927930309902400) (lf 1089541) (lf 1089541)) (node (lf 139101174472891) (lf 1144019870012129344) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 1044957166320730120) (lf 1876069) (lf 1876069)) (lf 70926620958785)) (node (node (lf 3825410057) (lf 6862945483724127797272) (lf 3825410057) (lf 3825410057)) (node (lf 8412670172896167502018) (lf 9298276032309361573990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474212521) (lf 1071986461069115404) (lf 128108474212521) (lf 128108474212521)) (lf 3375413)) (node (node (lf 1008911880251736216) (lf 131952939335708) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 102157552558725185994768402) (lf 127555362160688) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107241) (lf 127550328799280) (lf 132507192107241) (lf 132507192107241)) (lf 3309929)) (node (node (lf 12685090997) (lf 8264925063722461151272) (lf 12685090997) (lf 12685090997)) (node (lf 12839366271999406669852) (lf 1044957171353976926) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 9445732872617296904260) (lf 16980599003) (lf 16980599003)) (lf 131954482855966))) (node (node (node (lf 13356032135) (lf 963886881576763476) (lf 13356032135) (lf 13356032135)) (node (lf 9298010295745849426076) (lf 8486313017503677579310) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681093) (lf 108856349163532) (lf 130307497681093) (lf 130307497681093)) (lf 141303956250849)) (node (node (lf 1286173) (lf 8486313005409049673752) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 108863664209928) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943843) (lf 8707709964190497603610) (lf 16040943843) (lf 16040943843)) (lf 3375425)) (node (node (lf 11745419399) (lf 8486511165991677591580) (lf 11745419399) (lf 11745419399)) (node (lf 16443482325) (lf 891820490371940420) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 1153051255569743920) (lf 2056403) (lf 2056403)) (lf 3252619)) (node (node (lf 1368215) (lf 9297996775047603634216) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 990876586591076360) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8781650087062056714310) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1035935127954047016))) (node (node (node (lf 1204243) (lf 1117015865977405536) (lf 1204243) (lf 1204243)) (node (lf 12819325087) (lf 1080987068354265146) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 891820483057057804) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211529)) (node (node (lf 1302559) (lf 8412724187497681911832) (lf 1302559) (lf 1302559)) (node (lf 1695939) (lf 108863664209932) (lf 1695939) (lf 1695939)) (node (lf 132507057627309) (lf 1153006175592775706) (lf 132507057627309) (lf 132507057627309)) (lf 3342663)) (node (node (lf 19998916654) (lf 9297915704756752678942) (lf 19998916654) (lf 19998916654)) (node (lf 8120967255) (lf 108857020432435) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 1062952873400860732) (lf 16712114357) (lf 16712114357)) (lf 3539327)) (node (node (lf 12953526441) (lf 9298113868637915480104) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 882808885621522440) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 1153043558988234832) (lf 139104127525053) (lf 139104127525053)) (lf 16107536451)))) (node (node (node (node (lf 548883) (lf 878307492936286266) (lf 548883) (lf 548883)) (node (lf 35738222026805) (lf 109963243782196) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321437) (lf 1153030364848504840) (lf 15101321437) (lf 15101321437)) (node (lf 9445881518900173848766) (lf 9445804952201567518828) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1237015) (lf 774704908015468568) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 9150593983432754987092) (lf 680003) (lf 680003)) (node (lf 132506789404901) (lf 140746078945292) (lf 132506789404901) (lf 132506789404901)) (lf 3309861)) (node (node (lf 1581215) (lf 8264898035527627112476) (lf 1581215) (lf 1581215)) (node (lf 1695943) (lf 1112496870435356698) (lf 1695943) (lf 1695943)) (node (lf 140203907735759) (lf 1062957271447273520) (lf 140203907735759) (lf 140203907735759)) (lf 3318163)) (node (node (lf 167130062790702) (lf 864785697729937448) (lf 167130062790702) (lf 167130062790702)) (node (lf 14967070875) (lf 129754385449040) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284712) (lf 1044942872669454404) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 963877533110681628))) (node (node (node (lf 106501) (lf 1135014321366990912) (lf 106501) (lf 106501)) (node (lf 139101174472885) (lf 963886880033259604) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806341) (lf 1071984262045827080) (lf 6778806341) (lf 6778806341)) (lf 141304359002361)) (node (node (lf 32437539397651) (lf 837764098891923480) (lf 32437539397651) (lf 32437539397651)) (node (lf 8412670172895966150788) (lf 12013461516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835670185) (lf 882790193923751962) (lf 136904835670185) (lf 136904835670185)) (lf 3522869)) (node (node (lf 160535408967720) (lf 7084360458003596869660) (lf 160535408967720) (lf 160535408967720)) (node (lf 14430134419) (lf 140754065293360) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 999920069864292400) (lf 132507124990184) (lf 132507124990184)) (lf 3260781)) (node (node (lf 466983) (lf 9297942731852075089960) (lf 466983) (lf 466983)) (node (lf 123709890978005) (lf 107756703023112) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 999907975236288582) (lf 17114816699) (lf 17114816699)) (lf 107213927809064))) (node (node (node (lf 9740061028098481635332) (lf 1117009268907638868) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362592287) (lf 8486529190285791756334) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 127550328537100) (lf 134706081079493) (lf 134706081079493)) (lf 9482770506747171700960)) (node (node (lf 51131384569869) (lf 8486340027006813945880) (lf 51131384569869) (lf 51131384569869)) (node (lf 15570903238) (lf 120958292295688) (lf 15570903238) (lf 15570903238)) (node (lf 200118431989860) (lf 8560172040397571784730) (lf 200118431989860) (lf 200118431989860)) (lf 3522881)) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 6376054855) (lf 135802840023108) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 8707746011679214305340) (lf 1728691) (lf 1728691)) (lf 3449251)) (node (node (lf 4362543157) (lf 8265006128515753967656) (lf 4362543157) (lf 4362543157)) (node (lf 52232909938719) (lf 1071941381091704840) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768189) (lf 9445777909713082318918) (lf 141304224768189) (lf 141304224768189)) (lf 1116999921246863400))) (node (node (node (lf 1728659) (lf 131956697751652) (lf 1728659) (lf 1728659)) (node (lf 1581121) (lf 1080987068756918336) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 1044942872669356044) (lf 131407277777063) (lf 131407277777063)) (lf 3178765)) (node (node (lf 10671579287) (lf 8486529178191163850776) (lf 10671579287) (lf 10671579287)) (node (lf 1925315) (lf 12013142028) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 8560289133987883630618) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342667)) (node (node (lf 1540269) (lf 8264952079822667284510) (lf 1540269) (lf 1540269)) (node (lf 6510256153) (lf 1112510067527876678) (lf 6510256153) (lf 6510256153)) (node (lf 16443547861) (lf 8707854098070271393852) (lf 16443547861) (lf 16443547861)) (lf 878294296514854936)) (node (node (lf 16711622825) (lf 8486511172588747358248) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 1044938474622779400) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513899808129212) (lf 1071986461069115472) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 139651064365182)))) (node (node (node (node (lf 1597573) (lf 131954483085370) (lf 1597573) (lf 1597573)) (node (lf 68723570860085) (lf 1008908582655885370) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 129749620490248) (lf 6913040483) (lf 6913040483)) (lf 70927023841377)) (node (node (lf 2080563219) (lf 6198817661073102192664) (lf 2080563219) (lf 2080563219)) (node (lf 1859779) (lf 9150621011627589025888) (lf 1859779) (lf 1859779)) (node (lf 132506789404873) (lf 1071977664975962124) (lf 132506789404873) (lf 132506789404873)) (lf 3244331)) (node (node (lf 15100780697) (lf 9297915703657241051164) (lf 15100780697) (lf 15100780697)) (node (lf 184724396580942) (lf 135802302988336) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 990900775847247920) (lf 140203773452463) (lf 140203773452463)) (lf 3539301)) (node (node (lf 434227) (lf 1008900885806055464) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 130853897093200) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 8191345268403510935620) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 131954482839580))) (node (node (node (lf 1105927) (lf 123158725681248) (lf 1105927) (lf 1105927)) (node (lf 103915996946589) (lf 131956429127776) (lf 103915996946589) (lf 103915996946589)) (node (lf 7852597349) (lf 882790193923571724) (lf 7852597349) (lf 7852597349)) (lf 141304358969537)) (node (node (lf 10404369013426366930962) (lf 963864888458526744) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12027736546106338197510) (lf 16575987720) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893035) (lf 999883785980215322) (lf 893035) (lf 893035)) (lf 3473719)) (node (node (lf 6912548903) (lf 9297969746852769595420) (lf 6912548903) (lf 6912548903)) (node (lf 5704933445) (lf 103366106153020) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 1153042459476590640) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3211631)) (node (node (lf 1515687) (lf 8264952085320225423400) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 122052099014664) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 1153030364848586822) (lf 2072701) (lf 2072701)) (lf 864783491928686632))) (node (node (node (lf 17985282052) (lf 131955758227542) (lf 17985282052) (lf 17985282052)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 1099005867797004484) (lf 882808885621522444) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 9482761497348356702400)) (node (node (lf 12684861595) (lf 1008916277895102488) (lf 12684861595) (lf 12684861595)) (node (lf 876623) (lf 130853897093128) (lf 876623) (lf 876623)) (node (lf 132507057873125) (lf 8191246166121964421146) (lf 132507057873125) (lf 132507057873125)) (lf 3227973)) (node (node (lf 7046766601) (lf 1117024659453181980) (lf 7046766601) (lf 7046766601)) (node (lf 1108007568553951430) (lf 999906877402497092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 8191246184813662093372) (lf 8121131061) (lf 8121131061)) (lf 3375485)) (node (node (lf 4362543129) (lf 963880282695057448) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 108856349163528) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 999920069864292432) (lf 141304224719085) (lf 141304224719085)) (lf 95669054890030))) (node (node (node (lf 14295670931) (lf 131956831969382) (lf 14295670931) (lf 14295670931)) (node (lf 70922862567473) (lf 131955624050772) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266394310) (lf 108857020432396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293453)) (node (node (lf 1302679) (lf 9298194924635115274264) (lf 1302679) (lf 1302679)) (node (lf 15906480325) (lf 127550328561676) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 882808885621522480) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260753)) (node (node (lf 15839232173) (lf 8412553054010376405022) (lf 15839232173) (lf 15839232173)) (node (lf 1794139) (lf 1071965570347876403) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 9445777904215524180028) (lf 991351) (lf 991351)) (lf 109964250251288)) (node (node (lf 4094124059) (lf 9371954888128416448552) (lf 4094124059) (lf 4094124059)) (node (lf 1843297) (lf 107757508788232) (lf 1843297) (lf 1843297)) (node (lf 70927023726687) (lf 8707863122861712195676) (lf 70927023726687) (lf 70927023726687)) (lf 131954482987054)))) (node (node (node (node (lf 1335443) (lf 109964250579008) (lf 1335443) (lf 1335443)) (node (lf 68723839311901) (lf 1008911881190768704) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772475619) (lf 1044956066809085960) (lf 15772475619) (lf 15772475619)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 8486213926217247342616) (lf 14429708439) (lf 14429708439)) (node (lf 117111747322053) (lf 1080990369707769956) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388489) (lf 1071978764487606284) (lf 132506789388489) (lf 132506789388489)) (lf 3211569)) (node (node (lf 1581209) (lf 864785696924631068) (lf 1581209) (lf 1581209)) (node (lf 184724396580942) (lf 12013142064) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 1071965570347876400) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457383)) (node (node (lf 1466531) (lf 1116987276863143976) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 140746079264848) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 9445723865418042146884) (lf 8389615675) (lf 8389615675)) (lf 878294296917508126))) (node (node (node (lf 1237127) (lf 16107765955) (lf 1237127) (lf 1237127)) (node (lf 7084401006900703232156) (lf 131956697563236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7852564549) (lf 1044919782924828684) (lf 7852564549) (lf 7852564549)) (lf 141304224751841)) (node (node (lf 981871590655615122) (lf 6862972505321892069400) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8486466157489772093634) (lf 16576282632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007723) (lf 7231970438291049119770) (lf 1007723) (lf 1007723)) (lf 3440955)) (node (node (lf 11342766215) (lf 1080969474154692636) (lf 11342766215) (lf 11342766215)) (node (lf 14832804051) (lf 1112510066856788028) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 1153043558988234800) (lf 2007219) (lf 2007219)) (lf 3482023)) (node (node (lf 1466519) (lf 9371756729744811786280) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 140746078388232) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492541) (lf 8781641079862801956934) (lf 70926889492541) (lf 70926889492541)) (lf 963877533915988008))) (node (node (node (lf 1695879) (lf 1026943873429831776) (lf 1695879) (lf 1695879)) (node (lf 12953575599) (lf 1008916280176803898) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 1044938474622779404) (lf 61029942616135) (lf 61029942616135)) (lf 3416479)) (node (node (lf 1548445) (lf 8265096191712208519192) (lf 1548445) (lf 1548445)) (node (lf 1695949) (lf 103366105989132) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 999883785980477466) (lf 139104396091621) (lf 139104396091621)) (lf 3162439)) (node (node (lf 15570641062) (lf 9372080982320913285148) (lf 15570641062) (lf 15570641062)) (node (lf 9076798001593970114710) (lf 1062957276212330564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 9445624781828193304636) (lf 7852564533) (lf 7852564533)) (lf 3539325)) (node (node (lf 12953526453) (lf 1117002670025932840) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 127550328537096) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224522429) (lf 1153042459476590672) (lf 141304224522429) (lf 141304224522429)) (lf 13423370412))) (node (node (node (lf 14295670937) (lf 136355549569144) (lf 14295670937) (lf 14295670937)) (node (lf 12953575613) (lf 1117015866312949856) (lf 12953575613) (lf 12953575613)) (node (lf 9076870067985174806694) (lf 1062958370958917644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375389)) (node (node (lf 14966579355) (lf 8412426952121298173980) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 129754385448972) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538450182222) (lf 999902477677985840) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3227993)) (node (node (lf 7449485359) (lf 9150611968144450551838) (lf 7449485359) (lf 7449485359)) (node (lf 6376087635) (lf 120958292295760) (lf 6376087635) (lf 6376087635)) (node (lf 2040055) (lf 8117459212916736180292) (lf 2040055) (lf 2040055)) (lf 131954482806808)) (node (node (lf 105016045559963) (lf 9150620980841263448104) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 1062957271447273480) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 9445777921807710224476) (lf 141304358887647) (lf 141304358887647)) (lf 878304193998700596))))) (node (node (node (node (node (lf 548869) (lf 1116999922052169780) (lf 548869) (lf 548869)) (node (lf 1126003273486450842) (lf 1008901985586118702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 999907975236206600) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106334) (lf 9445777922907221852254) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 954862087250788484) (lf 1144050657881211000) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1153027620231151800) (lf 8265105231896812109908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 127550328799244) (lf 66527500738601) (lf 66527500738601)) (lf 3178789)) (node (node (lf 1302681) (lf 7084306414808068325404) (lf 1302681) (lf 1302681)) (node (lf 7449862223) (lf 846775146571595802) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 990899676335603760) (lf 132507192090799) (lf 132507192090799)) (lf 3162463)) (node (node (lf 1369129474381430824) (lf 783720904437121064) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832853147) (lf 135804584968272) (lf 14832853147) (lf 14832853147)) (node (lf 8658034793) (lf 9445624786226239815748) (lf 8658034793) (lf 8658034793)) (lf 878307490923020316))) (node (node (node (lf 872488965) (lf 1035935129564659776) (lf 872488965) (lf 872488965)) (node (lf 139100906021037) (lf 117661167353942) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430972003) (lf 1062971565098647560) (lf 59930430972003) (lf 59930430972003)) (lf 14167680482238421467200)) (node (node (lf 1253527) (lf 8264898033328603856920) (lf 1253527) (lf 1253527)) (node (lf 7822338331541218279556) (lf 1135043461646352504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803273) (lf 1153051255569743884) (lf 136905372803273) (lf 136905372803273)) (lf 3391797)) (node (node (lf 124256760676515) (lf 1116987276057837596) (lf 124256760676515) (lf 124256760676515)) (node (lf 14430150867) (lf 129754385449008) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 129749620490288) (lf 141303419363565) (lf 141303419363565)) (lf 3178861)) (node (node (lf 16443220149) (lf 8412499016312405999656) (lf 16443220149) (lf 16443220149)) (node (lf 105181121531399715726983196) (lf 1071978769118249054) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980598971) (lf 8781695121958818873412) (lf 16980598971) (lf 16980598971)) (lf 1116999920575774750))) (node (node (node (lf 9740061028098481635332) (lf 1008922877850550356) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9298023808193998979228) (lf 8264979110216524578862) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081112293) (lf 5369102348) (lf 134706081112293) (lf 134706081112293)) (lf 141303956250817)) (node (node (lf 33537051025421) (lf 7896044216647034552344) (lf 33537051025421) (lf 33537051025421)) (node (lf 127556839325892) (lf 135802974158856) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846282987) (lf 8781496940485470027802) (lf 16846282987) (lf 16846282987)) (lf 3408193)) (node (node (lf 15503581351) (lf 1080987066340999196) (lf 15503581351) (lf 15503581351)) (node (lf 16443416773) (lf 107757508788275) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 882808886426894396) (lf 2056371) (lf 2056371)) (lf 3375481)) (node (node (lf 2023591) (lf 9371783751342576058408) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 999883785980035080) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 9445732873716808532038) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 131952670171176))) (node (node (node (lf 1812127763) (lf 1135030264486920288) (lf 1812127763) (lf 1812127763)) (node (lf 17114325179) (lf 9150611983537613340730) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 107757508788236) (lf 131407277777123) (lf 131407277777123)) (lf 3227913)) (node (node (lf 52231030431771) (lf 8486511163792654336024) (lf 52231030431771) (lf 52231030431771)) (node (lf 1794255) (lf 108859637678092) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 8560280126788628873242) (lf 139104127590573) (lf 139104127590573)) (lf 3162443)) (node (node (lf 19999309870) (lf 1008900885134966814) (lf 19999309870) (lf 19999309870)) (node (lf 6510272537) (lf 108863664291910) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 1071960072789819452) (lf 16980549861) (lf 16980549861)) (lf 3277185)) (node (node (lf 12953526425) (lf 8265105207707556298792) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 891816085010481160) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131228) (lf 1062977062656868432) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 16107724972)))) (node (node (node (node (lf 1161964988953313284) (lf 109964250529850) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 35738222026781) (lf 131953476337716) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821471) (lf 120952453726216) (lf 17248821471) (lf 17248821471)) (lf 9408965512754617893054)) (node (node (lf 2080579607) (lf 6862891440528599253016) (lf 2080579607) (lf 2080579607)) (node (lf 1614019) (lf 1080987070233313366) (lf 1614019) (lf 1614019)) (node (lf 136904835916005) (lf 999920069864292364) (lf 136904835916005) (lf 136904835916005)) (lf 3326245)) (node (node (lf 1843359) (lf 8412471988117571960860) (lf 1843359) (lf 1843359)) (node (lf 16040845519) (lf 98416626106394) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 1071964470836232240) (lf 140203907735727) (lf 140203907735727)) (lf 3514795)) (node (node (lf 1369129474381430824) (lf 109962706878504) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569883) (lf 129750358917200) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 1062957271447371844) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1008913529384468508))) (node (node (node (lf 4630618117) (lf 1144021520621748288) (lf 4630618117) (lf 4630618117)) (node (lf 106115557073053) (lf 1008922876307046484) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745951333) (lf 1071986461069115400) (lf 64328745951333) (lf 64328745951333)) (lf 141304359002353)) (node (node (lf 50031738724379) (lf 864785696656195608) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 3422650376) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 891797393312710682) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359031)) (node (node (lf 160535408869380) (lf 7896017197248293535772) (lf 160535408869380) (lf 160535408869380)) (node (lf 14698569875) (lf 882808893070671932) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541484) (lf 1044956066809086000) (lf 140753663541484) (lf 140753663541484)) (lf 3309933)) (node (node (lf 93696104730989123072213014) (lf 9371729708147047514152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 108856348868616) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 1044943972181082182) (lf 16846250171) (lf 16846250171)) (lf 810740296400142376))) (node (node (node (lf 1188972293469052934) (lf 1135023667417153620) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8523358271) (lf 9150620984139798331438) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229124) (lf 129749620228108) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171569856)) (node (node (lf 1279072875734867994) (lf 9150422813661565763608) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 15570903236) (lf 127555362160648) (lf 15570903236) (lf 15570903236)) (node (lf 200119438647402) (lf 8707745992987516633114) (lf 200119438647402) (lf 200119438647402)) (lf 3547567)) (node (node (lf 26940786663433) (lf 8486529180390187106332) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834326425623) (lf 990899682174271556) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056518695862450) (lf 9445615774628938547260) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539321)) (node (node (lf 3825639449) (lf 9150449844055423057960) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 1153006175592333320) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180253) (lf 8781713137456840015942) (lf 139105067180253) (lf 139105067180253)) (lf 1134999473396146216))) (node (node (node (lf 10403111059) (lf 1117018065000661092) (lf 10403111059) (lf 10403111059)) (node (lf 35738356260913) (lf 1117024661869101120) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108608413863) (lf 1062957271447273484) (lf 128108608413863) (lf 128108608413863)) (lf 3195149)) (node (node (lf 1302683) (lf 9150611964845915668504) (lf 1302683) (lf 1302683)) (node (lf 1925339) (lf 7986610188) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 8781650062872800903194) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178833)) (node (node (lf 15839232173) (lf 8412526032412612132894) (lf 15839232173) (lf 15839232173)) (node (lf 8120868889) (lf 999907980940656710) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 8781641074365243818044) (lf 16443547829) (lf 16443547829)) (lf 107213927677976)) (node (node (lf 16711622809) (lf 1080987067146305576) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 1062952873400696840) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9335178535360133824700) (lf 1153051255569743952) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 878307492130979886)))) (node (node (node (node (lf 1204359) (lf 1116999922454822970) (lf 1204359) (lf 1204359)) (node (lf 68723570860061) (lf 131953878990906) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181475939) (lf 130849266335752) (lf 7181475939) (lf 7181475939)) (lf 70927023841345)) (node (node (lf 5838725143) (lf 774706007527112728) (lf 5838725143) (lf 5838725143)) (node (lf 1613893) (lf 1117024664016584800) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1153042459476590604) (lf 132506789404841) (lf 132506789404841)) (lf 3309867)) (node (node (lf 1581213) (lf 9371702679952213475356) (lf 1581213) (lf 1581213)) (node (lf 184724396580942) (lf 107764152565808) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773255855) (lf 999907975236206640) (lf 140203773255855) (lf 140203773255855)) (lf 3359079)) (node (node (lf 483379) (lf 1026915284315570216) (lf 483379) (lf 483379)) (node (lf 53332555816989) (lf 130849870561360) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 8560280149878373056580) (lf 2056315) (lf 2056315)) (lf 1116999920441557020))) (node (node (node (lf 1543577607) (lf 125357748936804) (lf 1543577607) (lf 1543577607)) (node (lf 139100905971885) (lf 1117015864433901664) (lf 139100905971885) (lf 139100905971885)) (node (lf 7047258181) (lf 891797393312530444) (lf 7047258181) (lf 7047258181)) (lf 141304358904033)) (node (node (lf 10404369013426501148690) (lf 1008900884732313624) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 98531217821735768159698950) (lf 98416625664008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255299691) (lf 1062934181702926362) (lf 8255299691) (lf 8255299691)) (lf 3506487)) (node (node (lf 6912598055) (lf 7084387479601361141788) (lf 6912598055) (lf 6912598055)) (node (lf 6241820741) (lf 103362079621180) (lf 6241820741) (lf 6241820741)) (node (lf 2056437) (lf 1044957166320730160) (lf 2056437) (lf 2056437)) (lf 3285391)) (node (node (lf 1515671) (lf 8486313014205142695976) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 127550328242184) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889607277) (lf 8191345269503022563398) (lf 70926889607277) (lf 70926889607277)) (lf 878307491728326696))) (node (node (node (lf 17985404941) (lf 1117010368419266646) (lf 17985404941) (lf 17985404941)) (node (lf 8523341871) (lf 9150422829054728552500) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260036) (lf 891816085010481164) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195139)) (node (node (lf 14832345243) (lf 131954818351128) (lf 14832345243) (lf 14832345243)) (node (lf 876611) (lf 135805658841096) (lf 876611) (lf 876611)) (node (lf 139104396091627) (lf 8707755000186771390490) (lf 139104396091627) (lf 139104396091627)) (lf 3260741)) (node (node (lf 57727649128457) (lf 1135039057962696732) (lf 57727649128457) (lf 57727649128457)) (node (lf 1108007568553951382) (lf 1112511166905303108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 8560181066288524214332) (lf 8389566565) (lf 8389566565)) (lf 3391869)) (node (node (lf 8120705081) (lf 1008916278968844328) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424395685918) (lf 5369102344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719037) (lf 1044956066809086032) (lf 141304224719037) (lf 141304224719037)) (lf 107214062059566))) (node (node (node (lf 12147990681) (lf 1117019164512288870) (lf 12147990681) (lf 12147990681)) (node (lf 11806208975238779568176) (lf 1008923977697722454) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870068535266394278) (lf 990900775847247884) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221)) (node (node (lf 1564831) (lf 1135039057694261272) (lf 1564831) (lf 1564831)) (node (lf 15906611405) (lf 127555362160652) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 891816085010481200) (lf 1957999) (lf 1957999)) (lf 3293521)) (node (node (lf 1433647) (lf 8412724190796216795166) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 1071965570952183878) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8781713131959281877052) (lf 1040503) (lf 1040503)) (lf 954870333587488792)) (node (node (lf 4228341787) (lf 1080989266169593896) (lf 4228341787) (lf 4228341787)) (node (lf 6510338141) (lf 990899676335603720) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634747966) (lf 8781650099156684619868) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1116999921649516590)))) (node (node (node (node (lf 1597587) (lf 954870336271843392) (lf 1597587) (lf 1597587)) (node (lf 68723570810909) (lf 131954281644096) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 1062970465587003400) (lf 15504007331) (lf 15504007331)) (lf 70926889590881)) (node (node (lf 14429642887) (lf 9297870665461944008728) (lf 14429642887) (lf 14429642887)) (node (lf 125907840344261) (lf 9150621013826612281444) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 1062977062656868364) (lf 132506789388457) (lf 132506789388457)) (lf 3244337)) (node (node (lf 1843353) (lf 109962706780188) (lf 1843353) (lf 1843353)) (node (lf 22549364817) (lf 16576544816) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762365821102) (lf 1153030364848504880) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3506535)) (node (node (lf 1466515) (lf 1135001675372658728) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 140754065293392) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 8560289157077627813956) (lf 8523833403) (lf 8523833403)) (lf 878307491057238046))) (node (node (node (lf 1368199) (lf 136352865214584) (lf 1368199) (lf 1368199)) (node (lf 9298023808194401697964) (lf 1135043457082949752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280644) (lf 1062934181702746124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304224751809)) (node (node (lf 981886983952629915) (lf 6862999526919656341528) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7896134315035445444742) (lf 103366105989128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 846761397710192666) (lf 16040960235) (lf 16040960235)) (lf 3506491)) (node (node (lf 15503532199) (lf 9298023790048298139676) (lf 15503532199) (lf 15503532199)) (node (lf 14295916741) (lf 999902477677985843) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 1062977062656868400) (lf 2056439) (lf 2056439)) (lf 3359091)) (node (node (lf 1564839) (lf 7084387486198430908456) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 84665616777224) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889361469) (lf 9445723866517553774662) (lf 70926889361469) (lf 70926889361469)) (lf 1008898681950724136))) (node (node (node (lf 1433759) (lf 1035951072684589152) (lf 1433759) (lf 1433759)) (node (lf 12953575583) (lf 1117002671233892410) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798918) (lf 1062952873400696844) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)) (node (node (lf 1810589) (lf 9150539907251877609496) (lf 1810589) (lf 1810589)) (node (lf 1679555) (lf 107764152565772) (lf 1679555) (lf 1679555)) (node (lf 132507057823917) (lf 1044919782925271066) (lf 132507057823917) (lf 132507057823917)) (lf 3211591)) (node (node (lf 127555698237606) (lf 774711505487986718) (lf 127555698237606) (lf 127555698237606)) (node (lf 6510272597) (lf 1071964475467087940) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 990895278289190972) (lf 16980582645) (lf 16980582645)) (lf 3359103)) (node (node (lf 12416622761) (lf 7896161319033439420456) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 129749620228104) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 1044957166320730192) (lf 139104664527069) (lf 139104664527069)) (lf 123158389948512))) (node (node (node (lf 14295670941) (lf 138554572824700) (lf 14295670941) (lf 14295670941)) (node (lf 17248559295) (lf 131956832010342) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 1071965570347876364) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 14966841503) (lf 9297870667660967264284) (lf 14966841503) (lf 14966841503)) (node (lf 6376005711) (lf 129750358917132) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 1071960072789655600) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3178845)) (node (node (lf 16040452263) (lf 9150620975343705309214) (lf 16040452263) (lf 16040452263)) (node (lf 6376087579) (lf 135804450734160) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 8191246189211708604484) (lf 2089207) (lf 2089207)) (lf 1116999920173121560)) (node (node (lf 138001394393243) (lf 1117024660258488360) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 1071964470836232200) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 8781713149551467921500) (lf 141304358887615) (lf 141304358887615)) (lf 878307492533633076))))) (node (node (node (node (node (lf 155655) (lf 1135014320561684532) (lf 155655) (lf 155655)) (node (lf 1126004372998078618) (lf 837768498280611892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 1062958370958917640) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106302) (lf 8781713150650979549278) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 954862087519223940) (lf 1144052856904466556) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 565315) (lf 9150548947436481200212) (lf 565315) (lf 565315)) (node (lf 1621361843598311464) (lf 129749620490252) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3195173)) (node (node (lf 12953313433) (lf 900812294920142876) (lf 12953313433) (lf 12953313433)) (node (lf 14966972615) (lf 846761400327438362) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 999906875724562480) (lf 140203907735783) (lf 140203907735783)) (lf 3211615)) (node (node (lf 1369129474381430824) (lf 810742502201393192) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967070931) (lf 127555362160720) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 990899676335702084) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 109964250284060))) (node (node (node (lf 73733) (lf 131954483134528) (lf 73733) (lf 73733)) (node (lf 106115557138605) (lf 16107765932) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258211) (lf 1071978764487606280) (lf 7047258211) (lf 7047258211)) (lf 14167680482238421270592)) (node (node (lf 1515673) (lf 8486258962213521129496) (lf 1515673) (lf 1515673)) (node (lf 8412634141899923931268) (lf 1144050660901109880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803241) (lf 1153052355081388044) (lf 136905372803241) (lf 136905372803241)) (lf 3424565)) (node (node (lf 6778429481) (lf 1135001674567352348) (lf 6778429481) (lf 6778429481)) (node (lf 14698586323) (lf 130853897093168) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363561) (lf 130849266335792) (lf 141303419363561) (lf 141303419363561)) (lf 3195245)) (node (node (lf 1098981675520925874) (lf 8486285992607378423848) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441861148) (lf 3221323784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816747) (lf 9445777908613570691140) (lf 17114816747) (lf 17114816747)) (lf 1135014319085289502))) (node (node (node (lf 1188963496369373188) (lf 1035944475614822484) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362592315) (lf 9150422825756193669166) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132933) (lf 120952453464076) (lf 130307766132933) (lf 130307766132933)) (lf 141303956119745)) (node (node (lf 51129237069837) (lf 8264979098121896673304) (lf 51129237069837) (lf 51129237069837)) (node (lf 13490503876) (lf 12013142024) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 882790194729222170) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 15503515783) (lf 9150593952646429409308) (lf 15503515783) (lf 15503515783)) (node (lf 1098999269653364932) (lf 107764152664132) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 8117450201319434911804) (lf 1859795) (lf 1859795)) (lf 3408249)) (node (node (lf 9076653869361316282518) (lf 900825489865179176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 1044919782924828680) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852565098911132447113276) (lf 8707908146763358076998) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 131954482937896))) (node (node (node (lf 1237139) (lf 1144037463741677664) (lf 1237139) (lf 1237139)) (node (lf 17114325167) (lf 9150620990736868098106) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 990899676335603724) (lf 128108608643271) (lf 128108608643271)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 1080987066072563736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1925327) (lf 135802974158860) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 8707854079378573721626) (lf 139104127393965) (lf 139104127393965)) (lf 3195211)) (node (node (lf 163834346553390) (lf 1116987276192055326) (lf 163834346553390) (lf 163834346553390)) (node (lf 8120885273) (lf 108859637760070) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 1153024867290447932) (lf 16980549845) (lf 16980549845)) (lf 3309953)) (node (node (lf 16711688377) (lf 9150548923247225389096) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 103359462211592) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345131196) (lf 1071984262045827152) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 136352529481848)))) (node (node (node (node (lf 1106053) (lf 1008913531397734458) (lf 1106053) (lf 1106053)) (node (lf 68723839311931) (lf 1135006073687605300) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 122052099571720) (lf 17248821469) (lf 17248821469)) (lf 2105473)) (node (node (lf 1677910023) (lf 8412417942723020161048) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 9150593984532266614870) (lf 1630403) (lf 1630403)) (node (lf 128108608659625) (lf 1044956066809085964) (lf 128108608659625) (lf 128108608659625)) (lf 3162411)) (node (node (lf 1286297) (lf 1080956280014962716) (lf 1286297) (lf 1286297)) (node (lf 1827023) (lf 135800021450778) (lf 1827023) (lf 1827023)) (node (lf 131407411994799) (lf 1153029265336860720) (lf 131407411994799) (lf 131407411994799)) (lf 3375461)) (node (node (lf 167130062790696) (lf 954857690277511208) (lf 167130062790696) (lf 167130062790696)) (node (lf 16846119067) (lf 135805524607056) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 1071964470836330564) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1026927927893983260))) (node (node (node (lf 565253) (lf 116561655914580) (lf 565253) (lf 565253)) (node (lf 139101174472877) (lf 1117009267364134996) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430971973) (lf 1153052355081388040) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002337)) (node (node (lf 10404368998033204142098) (lf 109962706747416) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12027736550504854511682) (lf 12012584968) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 84667764441114) (lf 1925227) (lf 1925227)) (lf 3408183)) (node (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 1112496872717058108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541480) (lf 1062970465587003440) (lf 140753663541480) (lf 140753663541480)) (lf 3342701)) (node (node (lf 1515699) (lf 6862999535715749363752) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 5368807432) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 1062958370958999622) (lf 16846119099) (lf 16846119099)) (lf 878300894658461736))) (node (node (node (lf 1188972293469052932) (lf 1008923977362178134) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4228341791) (lf 9298194936729743179822) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 130849266073612) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770506746634698944)) (node (node (lf 1279072875734867980) (lf 9297996766251510611992) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 647235) (lf 135805256138760) (lf 647235) (lf 647235)) (node (lf 1639378441399517284) (lf 891797393983979546) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821)) (node (node (lf 3288670217) (lf 9150620974244193681436) (lf 3288670217) (lf 3288670217)) (node (lf 122609976631495) (lf 999906875724562483) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 891816085681651772) (lf 8389599349) (lf 8389599349)) (lf 3187075)) (node (node (lf 8120639541) (lf 9298023796645367906344) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 103358119936008) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180221) (lf 9445795924111591833670) (lf 139105067180221) (lf 139105067180221)) (lf 1135014319756378152))) (node (node (node (lf 12147957907) (lf 1135032463510175844) (lf 12147957907) (lf 12147957907)) (node (lf 70922862583857) (lf 1135039060378615872) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407143526599) (lf 1071964470836232204) (lf 131407143526599) (lf 131407143526599)) (lf 3244301)) (node (node (lf 12819095707) (lf 9298185917435860516888) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398220994) (lf 16576544780) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368015970476) (lf 8707908122574102265882) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211601)) (node (node (lf 1933485) (lf 9150395795362336374814) (lf 1933485) (lf 1933485)) (node (lf 8120967193) (lf 1112511167039520838) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 8781650081564498575420) (lf 16443416757) (lf 16443416757)) (lf 878304192119652376)) (node (node (lf 9150449853405299277976) (lf 9150593959243499175976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918370892693662) (lf 1153024867290284040) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872510601273245884) (lf 1153052355081388112) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 109964250431534)))) (node (node (node (node (lf 1335431) (lf 1135014320964337722) (lf 1335431) (lf 1335431)) (node (lf 35738221977629) (lf 1116994973712973882) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 140746078945288) (lf 15504023779) (lf 15504023779)) (lf 70927023808609)) (node (node (lf 14429659287) (lf 6641539518842936737816) (lf 14429659287) (lf 14429659287)) (node (lf 1459212463387459588) (lf 1135039062526099552) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835915977) (lf 1044957166320730124) (lf 136904835915977) (lf 136904835915977)) (lf 3326251)) (node (node (lf 1843357) (lf 810742501396086812) (lf 1843357) (lf 1843357)) (node (lf 22549241934) (lf 135802839924784) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017742) (lf 1044943972181000240) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408231)) (node (node (lf 1482931) (lf 1035922483570327592) (lf 1482931) (lf 1482931)) (node (lf 68725718605853) (lf 140746078945331) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523849851) (lf 8707854102468317904964) (lf 8523849851) (lf 8523849851)) (lf 1135014318951071772))) (node (node (node (lf 2617319431) (lf 126457260564582) (lf 2617319431) (lf 2617319431)) (node (lf 139100905971869) (lf 1135030262943416416) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852630117) (lf 84667764260876) (lf 7852630117) (lf 7852630117)) (lf 141304358904001)) (node (node (lf 120409073901723) (lf 1116987275789402136) (lf 120409073901723) (lf 120409073901723)) (node (lf 127008023060679) (lf 135800021008392) (lf 127008023060679) (lf 127008023060679)) (node (lf 909419) (lf 1071941381091885082) (lf 909419) (lf 909419)) (lf 3522871)) (node (node (lf 11342766243) (lf 9297996768450533867548) (lf 11342766243) (lf 11342766243)) (node (lf 7852433477) (lf 135802303152188) (lf 7852433477) (lf 7852433477)) (node (lf 2007267) (lf 1062971565098647600) (lf 2007267) (lf 2007267)) (lf 3309935)) (node (node (lf 1564851) (lf 9150395800859894513704) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 129749619933192) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019293) (lf 8560280150977884684358) (lf 68727732019293) (lf 68727732019293)) (lf 109964250382376))) (node (node (node (lf 147336437276676) (lf 1135024766928781398) (lf 147336437276676) (lf 147336437276676)) (node (lf 8523341855) (lf 1080987067951611956) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611204) (lf 103359462211596) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3252619)) (node (node (lf 12684861595) (lf 1117002668952191000) (lf 12684861595) (lf 12684861595)) (node (lf 876635) (lf 140749501890568) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 8781541976481743814682) (lf 139104127639781) (lf 139104127639781)) (lf 3293509)) (node (node (lf 12349415590) (lf 9298275991627431346204) (lf 12349415590) (lf 12349415590)) (node (lf 1108003719927611542) (lf 1044942877702815812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 8707755018878469062716) (lf 8389566549) (lf 8389566549)) (lf 3416479)) (node (node (lf 8120639529) (lf 1026930677478359080) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195735) (lf 120952453464072) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653533) (lf 1062970465587003472) (lf 141304224653533) (lf 141304224653533)) (lf 107214464712756))) (node (node (node (lf 12147957893) (lf 1135033563021803622) (lf 12147957893) (lf 12147957893)) (node (lf 96718788228421268288241712) (lf 1117010368754810966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076843046387410583718) (lf 999907975236206604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162395)) (node (node (lf 1826975) (lf 6641539521041959993372) (lf 1826975) (lf 1826975)) (node (lf 129757137707204) (lf 127551335628812) (lf 129757137707204) (lf 129757137707204)) (node (lf 69826438324327) (lf 103359462211632) (lf 69826438324327) (lf 69826438324327)) (lf 3342673)) (node (node (lf 3288719399) (lf 8486511167091189219358) (lf 3288719399) (lf 3288719399)) (node (lf 6241869907) (lf 1112519963132674118) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 9445804925813288452156) (lf 974951) (lf 974951)) (lf 1008913529116033048)) (node (node (lf 8254873627) (lf 9298185926231953539112) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 999906875724562440) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711704186634616894) (lf 9445732885811436437596) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597603) (lf 963877535526600768) (lf 1597603) (lf 1597603)) (node (lf 106115557187765) (lf 1116998272247857216) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772442787) (lf 1071977664975962120) (lf 15772442787) (lf 15772442787)) (lf 70926889590849)) (node (node (lf 7895918115861830975622) (lf 774711505085333528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125908377215173) (lf 1117024664285020260) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 1071984262045827084) (lf 136904835899593) (lf 136904835899593)) (lf 3260721)) (node (node (lf 15101075609) (lf 954857689472204828) (lf 15101075609) (lf 15101075609)) (node (lf 5839167571) (lf 120958292295728) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 120952453726256) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539303)) (node (node (lf 1482805) (lf 1144008874627416104) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 999920069864292403) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 8707863109667572662340) (lf 17114833147) (lf 17114833147)) (lf 109964250300446))) (node (node (node (lf 1630343) (lf 138551888470140) (lf 1630343) (lf 1630343)) (node (lf 9298023808194401697948) (lf 1144050656337707128) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132963) (lf 103358119936012) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686305)) (node (node (lf 981886983818403986) (lf 7896017195049270280216) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8486430125394151096454) (lf 107764152565768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 8117414153830718210074) (lf 15906726115) (lf 15906726115)) (lf 3522875)) (node (node (lf 11745419427) (lf 8412679153700431380508) (lf 11745419427) (lf 11745419427)) (node (lf 134705007206597) (lf 999902479355985980) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023603) (lf 1071984262045827120) (lf 2023603) (lf 2023603)) (lf 3391859)) (node (node (lf 1564823) (lf 8264979106917989695528) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 882790193923571720) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68726792364093) (lf 8560289158177139441734) (lf 68726792364093) (lf 68726792364093)) (lf 1008913530189774888))) (node (node (node (lf 1695903) (lf 131956428505155) (lf 1695903) (lf 1695903)) (node (lf 17114341567) (lf 8412724206189379584058) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 1071960072789655564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707)) (node (node (lf 14832607389) (lf 8265105198911463276568) (lf 14832607389) (lf 14832607389)) (node (lf 1794253) (lf 135802839924748) (lf 1794253) (lf 1794253)) (node (lf 139104396091597) (lf 1062934181703188506) (lf 139104396091597) (lf 139104396091597)) (lf 3227975)) (node (node (lf 15570763945) (lf 8264898036627138740254) (lf 15570763945) (lf 15570763945)) (node (lf 8120885333) (lf 1112519962998456388) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 999902477678149692) (lf 16712114405) (lf 16712114405)) (lf 3383707)) (node (node (lf 12416622745) (lf 8265096200508301541416) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862863) (lf 130849266073608) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527037) (lf 1062971565098647632) (lf 139104664527037) (lf 139104664527037)) (lf 125357413204068))) (node (node (node (lf 810733705035399300) (lf 139654083887171) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953559225) (lf 136355549610104) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755045) (lf 1153030364848504844) (lf 66527500755045) (lf 66527500755045)) (lf 3359007)) (node (node (lf 1302685) (lf 774711505353768988) (lf 1302685) (lf 1302685)) (node (lf 7449747535) (lf 135805524606988) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 1153024867290284080) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195229)) (node (node (lf 16040583343) (lf 9298194927933650157598) (lf 16040583343) (lf 16040583343)) (node (lf 14967087323) (lf 122052099571763) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 8560181070686570725444) (lf 2023655) (lf 2023655)) (lf 1135014318682636312)) (node (node (lf 855787295844221082) (lf 9298275998224501112872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329681) (lf 1153029265336860680) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 9445804943405474496604) (lf 141304358756543) (lf 141304358756543)) (lf 109964250480692))))))
set_option maxRecDepth 524288 in
private def p26450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc78f46ab8316083c0b34093816202cc04986ab01d13c8602a866b0e9e19dc0f980b09e3f235417f83f305be0b6c78f82f11e0631ba78fc8d505fe0fcc16f82db08023c0c6494f1d8bf60fb215fc3f311aa0b7c16d8f03057d3c6e0a88e5e857f00fc1f982ff11aa100416f82dd05b63c6c17880f700c205d46988c1f1cba37e416182bf08da0fb42ff81809e37235417f82db01ee01840ba8d0d17fa3c6601280531e2f19cc78ac70b0d423c4e0a7818880071c94396874f0e1619dc33980029e233a1c02948d59dfa023c46a4f0f8b7e032c786c4cd1c4a015213ec27d0506071a785c19d03360082743ce2509991c8e77b8e14811f0bf4178808f084b1004646408f85fa0bc47878f0d05b63c4c788803f1e123c2c012815505f60bf417f82d3080237cc5cf8ba100a63974339866d0e161d4439686a10e46198c265818f0092013c2128249011e00dc051836f035a121c35b8e8708c53c4e17d82fd080236d2788c2fd05fe10046fa4f0f880234aa786c401183139760128e5c9e1710046f84f0988d20b0c47048d585f60bf416982db1afa00fc63488d500c205d45fb8f07804a3c060298eff8ce62d56385869502c9235617e8eff05fe368446a852705fa3bf46cf8c6905f635f401f8b5505a60fcc16f82dd05b603cc07f8bf7059a009402982bd0ce60d5438583250e5a0eec539c5b30999235616d82fd05f635f401f805d16aa0bfc6d082e105ba146c23480f3020a0b3446a82bd06d60d541928a729dfb3bf417a82f30802366e2038d9a9dfb0bd417982fd1e023bf272ec1551cb93c1638586a09e030bd417983f305be0b6c7808f038bf603dc1f64f0185fe10046cc4eff85fa3bf62008d929df703dc1f44df79df63bf41fd84011bed3bf677d8ddb07ea378a77dc3fd080e100c6e94ef980620bc41a082a49def03cc07a81c69deb04cc22f43ef8e161cb21f5c3ef05ca0faa281c50b0a060bba779c09906a93a362be82651d1918262be860883ff06640ff4ef18e9e1982777c40b07793bb60298eeb8cea1b0437b83169dd30cc414b4ee78cea12cc36086eb8dd60b62772c287005a0c5414b8ee38da21bba770c02d1dbf014c76ec3151db719d436086f68d73078403f41ff84c607fa2c7c57b0b1d07e60ca859b049e02a40fc867b8d721d7c33d80cc91b715ec46d4ed980a619bc0248ed78e8619922c9c57b03ce12942c94ea78af6164a3aecea70eb93b563a887269c6b15ec71a4e919d220682769c1ed1c693b262538ec89da3065405481f89d9f06540fc4ecd8d863b2e3af875c9d9315ec0f5858c9d8f3ae4029400380a2000c05746d18ea21b42762ce270cd53b0e1438ebb805a3aec02848db8956236a760c09b1d7f0c941ab4ebd850e014c75dc2971d7319d436086d89d6f1c143a786ec8d971b2c366875a8d4f1d2c3534eb58ebe1ae2759c49502791a962b48086827b04f423b465b8cb61a940d04eb1887e1532747ce8f03413a2e2bd8e8a91d3065412780a90ae6076404688e89d5f15ec0f5855d094e163274ec5651d393ab60f18eab84be0a12474c0e70d5706b447486808cbb197435541a183260682754c57d0b3e1812753c75f0e893a960cc85ab040d3a8e36387498e961d22750c49b0a613a5e0cc8e969d3f167c2f34e9d89b6179a747ce8f0e8d3a6e2a085e49d3319743654e9784b207fa38dc73b0e353a562bd855f1d2606cc2c6473d8af6158c0f0858c8cbf197c39e85329d27105c23b4e918d8a3a3e3ab86a49d1b16ac30446ad8cbe1ab40d647158ebe1c5223cc1450a1211e2745c55d0b193a262a281c69d0f197438f4e858b3e153270cc1991c313a0e0cc857d0b5615320d3c197034d3a0606f85e69c3316ac70c4e7f8966133273ec59f0c0d39ee45b8369116117be1c280ba8bd717bc29a85ea9cf324144d88211137939de0cc85a5040939d62a0844e9ce706640ff4e718ace17b2715c1ad1c561b0a4f0c57b13c1115e2bf8141083a11d2228c4510a6e115a552ca6d154a18545534e6f81ba0d041dc4e6d80d202ea226c56b0899196632c87229cd71ca4734c7430da5399e0de82849ccb079c2c948e98e961ac2470c28f057d23762bd88db83d6164a0afc5350a860d1a0adc15b0366057a1aec8db11ba23841ae88e893cf07b42c949e183da164246fc8df13ce27bc1ae89e091bf237c4f2835f13bd237e1b1836913b9236e46c88df06be236a46cc36306d22362731c145082e11d2730c55f0b15397e0158e5d80a6396e0c48e598cda1d4434d4e578e9e1a3a217c287085e00a414c465780a619bc32b86d30531395621784ca9ca719c4728c7350e01393e1438439005e0a62726c1530259392e01381530091392632c86949c8f12f41774e458dae1a2e385868a9c870e1c2a64e418ea21a4271fc38b05dd388e0158e2300a538f60178e3b829e38e601c80489c6f12dc0bd81649c6b15742c74e33805e054421a812c9c631d5c39f46db8e9e1b6a717c4b3099538b60d686a31c571d7c3564e298d1e1d3c3354e1d84d2167c70e4e278e9e19da712c72d0e1619ca711c12d0cde1a263a186889c4310c42654e1f8732155c2e24e1d8afa0f8431786089c370c3428f4e1984ca081a70bc2650b56080a70ac31100c1384e2be85131c23051423d4aa1954212044fe4e0f812e0d52706c1cb041609da22fc41308bd) (q (ReplayFast.packedGroup 6 0x28406e81229f07338406a8d569f03149c6b04f7382aa38e2348c1890d361d4434881648d2b1a540b4473f8e7e14ca7b8cf3719b13dbe0f98ce29ec707cc66c4f2f9ba6320c7878dde8d071c343414f2b9e7e338a6abcf3f19c135561d18c558dfe1bba5f2c0fb1e6d0d5e39387510ddd013e1ab8d571e56013c6a885b91ab6353c17e8d53081a0d5c6a78c5505fe0bf46a98d571e56013c6a885b91e5e356c6ac85b305f203dc5b382ed17ca009402986730cda1c2c3a886a10cc63d7c2938d5502aa39740248175006638527afc64f1ec614727aec02d1e8f3cc4029404f86ae353c62a82fd1aa60bfc6ac804f1ab62f946e3c02500a619d436086f71e7119961788dc6809f0dfc17c8b66809b1d0c3328001809e00040264efd80660122777c1751cb93b060658ebf866a3b0a6e3c28d1b8e0eda72ac33f067211aa6ffc28d00620aaa6e3c33f06721cb266bc5811d81335609c8180840306641004cd386fe3bba396c46b05dd1aae2c08ebe88d71314261854c86af3cac17c82d306ae11ac35582ff05fa3d7c3968f7119a603dc2fd8b6705da0e2c7b7802500a619cc336870b0ea21a543318cd71e1e371c66a4cd785f233447a580610a3a00cc2938f771b6d334e1698f7296cf03dc78e472d8b7616f46dc46ab9b5e16fc6d4446b98f616fc63a43579e560d5c3968f7d16ce36bc63985bb1b66103c2d986ab05da11ac6bc80dd16eb0d041e04b678b660b3c17e8c771b8216ec6e2840f0d560e1466980dd07820cc41a08ebb1af91aae2d986aa8e5b16cc1bf840b0d5703741de43579e560b7c17082f106ae3df45b38daf18e635e42dd8db3081e11ae2dd8db3005a2d945b485b305f20b4c02986730e161cb435086951caa36b429386ab0a3a146c2fe846b16e606d401d872296e709f40e385890ca51aae16981750d552d9e79585b305fa31dc6e08d7d0b7600b40298dc50cea1b0436c840f059e0a5c5b1c33101ba0eea1abcf2b06ae36bc63985bb1b660bc46bc802d00a619cc335870b0e9e1a8433b83c305f203dc7a18c011b6205ec0c5821b16ce2d8c1c982d103160624138820f04da05340498ccf01aa3d721abc2ff05e20be41ab8c7b1b9a360407b802d1e86301c0298dcf0ce609cc7ac43579e5616ec17f840b1bfe0f0c16f85b305f203dc1f48f4716ea00945b980530186086c33983bb0e160c94350818b02ea0d5c0304b7598fe3c7463e4b7385f20bfc1e18f2b0b7603dc7a380550ce61c2c3508f4d05a60154339870b0e5a132c33687510cc619ac3a786770cea1b0437b82f901ee3cac2dd83c305e216cc138820f04da2dd4030803316e63d0c21c8d8496e700945b9814d00912dd602a86730e161a54169817502cd2dce17f82df05a22dcc5ba809319ae0c7406a8efc8caf00b421c86569eff05d407180609efb3dec6d883051b553dee17f82fd1b853de61bf8f431d3e0fb27bbc15500913c762068f1c9eeb180c1f64f739b823c3c6da4f7185a631fc6e78f0f1b793dbe1698bad180e3c3c6014f6d8bf614727b5c40b1cdf0bc47374f698b4a08027b3c2930a993bc64e1820b13711a3e778868e9ecb0fe41d3400385a2000a7b0ce570e493cae7958f6099a731dc0628cd29ec705d4135818a9ec336bc6398f3d18013d7e1698dcd18fa3c3c6dd4f5d999e3cfc6d44f5b86620ea27aac6c10ce93cb606280549e573cac07182fd05a203dc0768d531e5a334c7aa8c769eb31c2c3508f4c9eaf1a3c3a786989eab031400146ff8ea21bfa7a9c0c908020e9a79dc42305553cae7958d5717ca3cf462a4f2b85fe3cec17e82f905a63cac6038f4718063c3c5d6435780760d5a795c2fd1ea63cac7aa4f539e763d4a795c2ff05fa3cec7ab840d1e553d462c083569e570bfc17c8f2b1ea21d442fd866307da0fac17482df05da0e2c2c08f5918f6335401280530ce61c2c34a8dc79e96018428e80330a4e01240aa8dc69eb30be416982d1099a3cf439287290e5631d461a874f0e861cd4064868f0da61c041d483311e96018428e8521001e00f42938c791d2610bc1558c629eaf0be47a88f531e863d566e08f3d18ed3d4e6e78f3d18fd3d466e68f3d18f93c7e39387511e3d3d3e26687270ea21a6c7a6c14f031d3d2e169817503e6059a7a4c37f07d93d1e6028c0918163d0e1bf85fb1e853d161bf8f4388120fb27a0c40506393cfe03485ee9e770b4c79d84cd0e4e1d443778f389e7b00947834f3b9aae09cc79587510d36063c0a78c069e73101c18e4f3780d20e2c05d4f358e021cd4379831c9e670154798c6750d821bdc18e4f2f9ab617ec6ac4f2d85a613346e04f2b8cda1c9c16984cd180e31ec794c02500a53c9e0a78f25863a063c791cf050de93c7e377831c9e0f0b4c7884f038b0215f41f84efd859e0fcc1de83bb011e0cc475d4dff85be0b6c2c0857d07cd37ee0dc854908e90afe028866b0cda1d3c3a886770cc602bc0038048811f023c78384011e060afc17f82db007e03dc0308175080e0bc416d8dff192a34cc6108f091cba37ea047cf071dfa023a783c4071e060afc17e82d31b4631c401f82db01ee01840ba8f0717fd3c0e20082bf05f63c0c2038d849e070afc17d82f1080e36f246ac02500910afe46a82bf1e3e100417882fb05fe0fcc16f82db1e0636ea78fc2bf11aa0bec17f83f305be0b6c7818d82857f) (ReplayFast.packedGroup 6 0xac614482b08e6b091c706442f81a210ba398c1991ed11c6638c870d85f63dea366c3091e111b061868f428d7f1b3435f46af8e961aba34bc6c10d2d1a36360868c8d6b1d4435a400d8ea20032343c7510d0d19f6386867c8e231cec388470b8eae1cfa382c7570ea919fe3af867e8df71c2c3b346f98e6a1d92374c7430df51b7e3a186de86471d3c19146b38e9e1aca373c74f0e611b963a787048a671d0429943238df20c8a16cc6e905b11ad637382d88d671b9416c41ad8d6a06b2358c6b303591abe35881ac8cab1abc0d6400d8caa0032759c57b1da5164e3228592827b15fc09e4eaf8afe3aca756c32b1de539f62be8e7c88f315fc23c4e95891a3a52749c57f1d25399631b8eac93cf15ec4f34e618af63982731c57b1cc938462bf8e6285830a3c16042bb851e0aea302c57d0c09081e0cc8206840b0664102460d8afa1832303c57d0c0d0cbe148832e8b2315ec2c8458d8af616322c5c57b0b150a9614682a48c1715f430544778afe11da707c57f1c2111ee2bf847a88e715fc23944758afe11d215ec28f05791086149842085470a3415142ab851a0aaa154c28d05510a9e14682a6824b066c0924dfb8b02383a1a9c58106a50d6e2c0835a86ab16041aa43598b020d6229fc53f1bf539ae31c8eae9cb30cc41dc47098e6a1c22336c66d0cc5195e14386569c630c24177472787061c9a70bc2db05ca0ee239bc70b0e6d355e22084490a99351e14682cb054d2e6e2f984fe972f0d241a58d5f171b0c3c1bf840b1df519b63a8866d00a52e2614c8b859cd6132a5c1c361008d2d8e1468ef88cd31b043344b3b8b7e0e9a59cc03911a91ca60d685331c621aba193c32707211c9e1c0854c8e333df418083031bc11ade0d686cd0d6d19e63a886788e03055400046d58cc61b4e3a8866c8d432ce459d81c68d2b0a441774677804a3dca33acd470b723532332c1991c2d17f638087350da912261b583a8885f03b479f42cf8b52182215fc5bf099909c6012815500a639640c7426d804a0afa101c9ff13e2185c501414d8bfa05fc28e40938332098c101404f8f561f640c187d48047013c17d80231ac6024c62b80c305f60c046af80f717ce009479e80530b6619d436086d9029a35740638f371979053617d82f90602357c1818d65166e2ccc167840b06fe19941dd8ee91a89024e02782fb0046358c62b82fb05f20c046af8be700720c0c6b280251e7a01542d986730cda1c2c3a886a10cc6024c6ae85b91ace10342fd8b6700920bb40aa8f811ebd024e2d982fb05f20c046af83031aca2cdc59982cf08160dfc3328d4516c63aea022c74b0e31008e027830105f6008c07180f701da336c64180c505a23c82011c04f1aae0c0417d80230186024c0228baf018a3cfc5e040938126374c0658c828127030c0498c8101923cdc61b4093818603140658f70808b011406180931906031479f8cda812709b417c8f43029a024a136c0c3190e031479f8cde829b0b4c2dd8f4e8127030c64580c51e55011617c8273008a2ebc6078c1701963d0c6064045843609cc17c8093008a053479e80cb1bad05366408c8b01922d9c1c58c368127320c79e8dde808b0be47a18c8b1e7a37b2011c04f05f6355c18082d300462ebc6078c13008a3c3c606404585f20b4c7a18c170b763c32011c023009e0bec18080450126374c6418ddf0b7e3cf2049c04f00460bec049804f004601146ab82d31e9e0bec17c82d30b7616fc6408ddb00aa2d9c339838b0e163d8c34a404585f6355c18082f9008a320c5c08b851bbe3cf402a85b30b7619cc6f1870b081e1a840c5818f02ea05540308ddd007a00ec293827d0c9e17f45b9404585f6355c17c840b06fe3d0c78180450127321c02a8f590ce501161698f4f05f60be42d985bb19162e6402a86650cda36443a886631c79008e02782fb1aae0b4c0228023175e30347878c128047013c6ab82fb008a0c041698f2f009e355c17d82f9008a09b4138827304d60c041688b8300462e245c68c871bda00945b38055071619ac3368cdf0e9e1d440f986770cc6024c0a68e388047013c17d82f905a60b4426687270e521cac3a887430e6a198c39086d30e023cf464083a90662322c20685fb16ce0ba416f8389091217b42b2855d0ca2149c6428155085e38e4632802305551226327864d0a4e160c6428155085e38e42448c6500463cea5c1c2fb0b662e5c2df8c871bda009420685fb00aa193c33685270ea22e0c6f24b9785f632046ed8025081a17ec02a864f0cda149c3a88dd51707198c7b9404584e60c0417d82f9008a303c7a18c16808b09b4138827304d60c0417d8b971906377c6f18f3d004a103c02a820f0cd619b43a787510cee198c0228cdb16ff035479f404585f60c045c18b7f00720b440224b97807209b4138827306020bec17c82d1059e102c1bf8f431e0637b46458b9b172e2e6479e802500aa16cc10786750cd619b433286c10e9e1d446c886d90cee198c14b8049066205341dd809301aa338a6abc30306020bec1698deb1912378407b8f0f1bb23e0c06180c51aad3e0e16982fb060637ac64483011bc203dc60a802500a619cc385866d0ea2198c335874f0cee1a8479e8f0f1bb23e0c7a64f85864a15327c1c30106060bec6f0840b00722e445ca82d104d609c4107826d1f060116049814d008a))) (q (q (ReplayFast.packedGroup 6 0x10c0e34fbb8962132a7dcc2f50bba0d0c1df4fb5805a01443378e691f053ec625e8e3e9c73054c71c44cf8846133a3b2c3090ec907de0fa81f70e5138ce719868b0dae3e0a7d0c4bd1c613aee0cf81289ac3158c7d04cf7869633da6aec07f0ade02026a7c40f077935160ee81a699ef0c0c22d82ae98af00b421a8b3497cf3ae414c4b33898212fc2a64b3186960ac2001cc5700062f9c5988d61166635747da8d5f1a892cde25b8f291eaa1baa599ccf700062ccc59b8d4f061600fc47084671f62351475d80889f6f1c9c2a684c105dd3ec617a844705460ce419f87270a9a13047d94d4f99ee353c7d88fa31a893ec60018f91888e3bea6b0cb3118ae35846ae8f911a8a2f9c6afc0251abd3e465f38f290ce61a2c00182f3004a3e447d84fb3851a0bcc1774d65896e1ad26b0cd6116622f9c62b800305ea33dc7db8d4f051e0c2c01f82bd1f66359425e82ef07020dfc72e835502ea03cc70a4fb798ae2f9c67b8fa51ac13ed617984471f6300c41534791897a0c2429187909f4307842c74ed980d60cba763c14f1f422ce2598cc5717ce3aec76c8b31058635140448cf69abf0cd414b86d91eaa3ca2044c025029e3ca4339866f0d163b5c7348001052e028419880838252067c008c0890022020a65ec14f0dab3ca436a88d4966b3b1c14c4b31859a358476c828f18ae2f9c0128ebb16622cd4185803f19ee05547d88d5d1e5219cc33786711e0a1a2c76b8e510092000401a80370142028c094812d033e156c0d08031011201fc351833100d21ab46af8cbd00c20de4063817504da092c0c24d5f81ee03b46af8cbd018e3d8a7d9c17b1cb93ec60018ebb16662cdc26b8efa9f5f03b403044d785e6110c225829f0e4e0efc26b82ee9f5b0e342a64fab8da63ca276cced918ad1a562ee85cd0e4e1a542a64fa981da002a76ccbe71a9e00e40128cf7029e3b62398c2610e613e9e25b86b29eb300c47ac4fa59f4219da7d1ce3d1f431b547944f9f9c8238da7cec5d709d13e6e0158f9980ae3e5e7148e369f2b19ac02b4f9381fe0182758c4451d611c6e38d86b09f0305d40c44ebb97ce315c01280c31f0233dc0a780570ce63c147248e371aca0c240c4817501fe3aea7c0cbe7004a030c6a78cf7029e3e0402b4f918846111c09681531ac13e3e19283549f1b12f429184ec9f170c3c1f64f8986f202ca7b1c3751ec53e1e7aa80509f0710d414c4f818cde3b5c71c4f7d85e6112c278856705553dee2b385e89ef31b6c33040038006315a7bac0291cd23cda3abc5270e9617ec3ab4f718bf60f9a049c5af0125133e2d984ce9ed309ac09142bb88d20aea7b1c3f5074538fe1868e3e9eb30cc41554f4f85da1d2a78ec5b909993c5e211812c9df3077c0d34ee98d661c925c4c28708722e226b1c1650d2e1baa3abc2ed0a2d0f2e063805480cb1c2c38b400b81a239b2001c3cb1aba358c00582d105a61d5c07180ed197a031c00184cd0b7201540768cbd01c619cc3358e491c4e02bc058806502e233dc0768cbd16622cd407f8105021605940fa888b123605dc0e98e2a8eaf3be4005475582ea3c62005c3cb1aba1d5407180ed197a031c005866b00a9002e1e58d5d018e358c259800a8eab3ba46b183cb1aba33dc339866b07de1d546b28be70eae12cc26686b30b723c746b34757850e0a246a28d4f007e385436681751cba35823aac6731c9219ac67b84b10eae2f9c78b817500c23d3c65e866b0eae1b6c00a8033007e353c14486b306e60dd405d8d5f022e1d523abc30f0616357c6a783750ead3d3e1bc86b30512353c7a1c1651e7f0c2c01f817500c13cee0168f37866a0a5a797c33d0a9938360688e0c9e570e2c3a54e2b9c5609e2790c5fb0c9d3c761b983750e96357a005ce2706f2002c0574f0d8ade069a005c00b0d653c26012805087970f2c1698d631dd219cc1f784cb08463bec21c8d449df70bc4018834105553be617c8cf717ce008c794803f0ce601847828b9782ea3c4a5bac02d052d260e25986b290230b0c5b1479188d2146a365c0a5014e071a1e5cee9079603b465e80f71abe0df406e810d1ac612cc33983ef0cd61acc26682870b6635141788b7487973ba4365840b081e0fcc06e8d630ce619ac72486db07961e4477a8e148f2300cc01f8d4f172e0ac21e5c66b1abe359c6b18b371aca14b425885f30f2232f42f78385017a3ab4746887f13062a441e586b28f2319ac3728f5506fa1bac1e9879110fe02a474688108d971b2c774cf2917cd1b2e67b80dd1ac619cc3358f551c921b2c6b28ee90bde0e1405e801503e238540ba84b302cd3ba636d8d631dd23bd60ba8ef389660592774ccbd0622358c70a8033007e353c1448ee91abe0df425986ea9dd30dfc3aa46cb8ce60fbc1c984b1099a132c2aa817b0e6e3c140c5818909fe09340e886150b2e09e436585c49da70c2c75dc03f00c13836034808096cf00ac02948d98b560994100476788160dfc18683ec8ecb11a4470475f807e1b323abc2890d651d561f4834905611d461868f788e9f0bec18b414d862205323a5c30d1e391d0e1888b668e830c347ba473f8aee3bd239dc36f11b1117e2bb845e88c315dc230445d8aee1172231c57708c50a5e143829685330a1c14c45878ae6161a2fbc5750bed17d62ba85f4856b0a2415a42af85120aba159c2890565) (ReplayFast.packedGroup 6 0xfb2869d0d317f543ee63690f9880240b27fac3751fe943de0658054a1eb0094879c0530da61bbc81f45e18bc2153251ac035146943c601f8020a1df0bac290505f896e417a0f4c1e902ad435601c90d4a1a7434c63650d5a1aa1d3a869cd0b1b1a009c0a78e5f21a6014c0ba8d810da60c2c01f86ef00c20c5c17e80f71b3d43b632a865b8ab6196a875c125004143a60c4869b1e0a390437a816505a60c5a873c4b709fa1ce40b24501807e1bd4280873705ae13ea872cc55074d438e8158316a1c3097c187860aa1bf12dc27f50dda0560c7286dc01708ae238271cc0271c71436630d84fe8e731a5c39c4e81876e0ee429c85431d01435e20b8472a1ab1bdc02450d38e9e1bdc59c4e5b9cb60152075c1f3019202ca036c06d01d602ea3b2c03f0ec92f9606b8be4815f031c0574e539ca60152280c30b0dea1bb439b86e507a60f3c071834900c20b040ba84590a01434608680609d7b0fdc75e408f862e023c18e50cf850214ba866c2ff05fa3682818c2df20613a1e2df84b11d0d432e0ca824f0d6d11e615b849308f11186099841308c14326188803f08de2382863c2ff0631431625990c386320d5c26550c180520a5a85fc06508bd40ce819845ea17b0bd417684d5077d0ace01c82b2a177053c02450b98186396285bc325216b026c1aa50b3874e3e1e7c38702a103420402b50b182aa2352806c37f081240327ded08100a901060208fbca15f03ec06050ad820a0fa218dc407063524e60628938946b00dc3564a2d946a0db45164edd9dba0142718c28f1c6142ae2098728a15300fc18582bc85770c2415d50a7812e3d42852ced70de20c72851c14f0001428672b8162a13f0bc4155509da0160c5a7fec4a902b50136026866e943303840084a11875e159c2f2491b87c209a430549199ea23ff41aa41d98ae6076404686ae922f246450889170416246a508c919041a08445044a0f832e286484e8a0f042a245a503c469007e0d5416049199232281c10b8a10a13b28641098211124d28660cc81971432281c10e8918a11f06640cb908ea137426c5108a0f0416286284dd09b1422084c504509b841e0864503509981ba0d040188086a12f3b8c18a50958052011a849c02d00a5424606f85db0775423e06f82810bb608fa846c15113e9411e292904694f710fc3934a778132008246bc2ed05ca149c232851a91a711bc16048d191a229dc469836311ad29de1b3836514f5234653a88d106de29da845c43113ad3fa61fd8ebd85fa0c6a547c5531fd12a2e0168ebc950f0bb41728a858afe15f428b48f98082238239dc8fd11ee084c47c435d86ba1cec542836506c22a2a542ca8706d62a3a39dc36d0e760d9c542508989620bfc359508789623c3a1eac0e306920f5280dd01b0631421606d82810245420e0638379015d420672983a2a0ff1bbc18b507d85fa1ad4377907a8d6b0dd417e86b4878319bc3698e690dde0a5c18a833107e60eee1dd82df078141ee2008314a0f3390477950779c92059a743ce8700ad17be06a85ee8bfb0a5c2fe83a2a0eb068c03f4ee587f63b92839c4b302d141c601c82b0a0df100419a831520db3b8c14b506b805a0142279c60b0c0a06c429a858e89d713ac17084f2a0d31424833c14508e941961c580bca0c70084785813f038d16862d085a305dd095612a85f4a0c311fc22f505f82f6059a82ec28d05e20bba712c02b08623892317c59f0c5e179282dc59d1d9d41662ab839f0b89415e31682670a1a39f282ac61520a7093413c50518a6a14e41ed8355037e1822827c5070c1541361258278a097140c303504985a61bc418b5047897a13ba822c59f0c113d961ba8f64a0870dfc18682eea0830c5c16984caa07f0bfc18b503d8862388a70dc5fb1c3540ee805874e8c1b09a43065039880a0c4a81bc3b907820dcc2d990358d661c942665033826a0592818c2ed09d940be17683b89e5f0d147974f71861a3dc2816c31520571bbc3698b66a053031c1bc83a2a04f390436984b30d6a01540568168a04b03440788e6ca04715ec2564f8d888e3e32810c5d7081e0ef417684e8a03b1b4c80e86ef0629407e26084bf067e0ce42a6501d807219ac33786db1dae011c1b282b0a0371acc3765019896610c480bc4cb025a1a36346872ea02b1bb41895013804e38e43a786f78cd21bda808c5fb07d5403e0a98e22a01b175c1db500b8dbe1bc2804c4cb06ae1d3a803c4b31daa132a712c4cb1c4a014a802c02520071d3c800cedb00a53ffe1bc86b49f1703dc7c5472d851e1cb27fec30711c13cde0148f369ff712f428e405f85ca017c7364ff98ada069a7fbc6890259391672282989feb0d2c1e84e33805e38ca722ce45025935961818d649fe7054c0004ff187120e1c7f04fef827e049216cc6df05b13fb625986b49fd717ec28b472d86121cb27f4c1cf0b0d3f9e0e1818084cb16ac13286069fcb1c142e14fe3871e0e347f0c4430896153220ec141083a04927efc4231c453f762b2844e9fb70df47ecc3050d653f5e1c7826104013f560be817f038d3f4e19d8b329fa30cac7a84fcf8306264a06cc0d91f9b01a405f4fcb861e0bba7e4c2ef017e16b4100432f80d60d3c1974fc78e221ac2299cecf0d7e14ca7e2c4b702c93f0e01d803d038d3f0659982ee9f7f12cc0b48e2900a93e861478fa09f7b)) (q (ReplayFast.packedGroup 6 0x12dc80d45159fd2402c28a4ca388023c741ab831295ff16042be83ea95fb05ec25b8d62896b3e9c36740e581ca31345d38029096a0bfc17d82fd189e310c6248afd2382311a57ec0f71da605d420a8c510c4f41e479c44b581ca2e9c6268627189212d40728c4d174e189c62483fb062a31343138c49050e1bbc21791e31861189e014862720de311a313c0f7061e2e34205837f06920fb42f88627189e42748388c431da605d48ac4627882a31442039096896b476c623441581ee1b0219bd1c1192503968f080e505fe0bec17e8b850052328c63d8c9901ee03f476983372382324219bc0f70052102c3608ca5080e3ce48b486f506621bec06e91d30c4d0cce2dc8e7e81cb2e148f08029052a0a1c57e8af920de324457f8c9907f60c5437786f50dda1bc46b386d11e0a1b9476b8c7b21820a6419b8333085e30f48ba837d082a437c65184b50e16053c0248001006a00dc05183610caa03941e850df86fa0c2c01f83fb238a0d241e880e31ed32e5c7694aff805241bc648830f01ee102c1bf83ed0be2467c37786f51ace1b4439b86fb18f6430401f8ed30662453c0ba80dd077616cc31390df1945189e06e80f7061e102c1bf83ed0be22bec57f86c102fa329436584071ed2189a8cfd03f0636467a1d3c5bf01920e9a8f2c27f0245478e1be8feca33f467c65151e1970a2eda8acc4b1207e456427f45ef81da17ba8efc6f11fd147760b7824482b304e40ac51dba2ae393a8ecc25b0509475e12d8180a22b445435d51d58db644b28e9c5b3077547461928dfb00fd473e21c814f22a947361a58830a3970d4c41851c984be182a8e3c1f32295471615e82c108d20b328e1c4710581470619a840122d1359e37786d121821bc476b86ed0db60bec83883611acd46fe16689d6a37b100418e4e5986fe39628ddc469058146e62df91b78962133270dc5271c3546d630085b0a36740fc62751b18e161c5c39f51af82ea43a28d6c379211146ae1a380849fcf06fc7f35097a12e393a8d4c4b3171300bc5c451a785f60bf468a4dcd85fe0bec6e651a5862e3c8e7918188a34740fc8d0cf9f0ddd3b8e7719150a33f1b04652504981ae02fa803d0070ddd2e16727802f087239a48248b84a33b0cc41b8519b84c206028ccc0e31e7d03f607e817f1da5461e1859186a32f0fbc71751959d5a00828c9c17b09fd40d62589034a32305fc07e8e14817b0e1405e518f81c63b4a06cc38501b13e1e7c3918d86f2031c1d3518b9f8a37628c4c57d0b0203dc1f851878afe160401f82c0998b331406280cb19d1331666280c71ad9461617f831a9d73015c75c8296a3070bfc17e8df4a3030bfc17d8c08a2ff0bec17e8c04a2fb10d48aa4fb785ea3eda8bdc2f509d20bb41db5179860641c28bbc2fd22eb0df43594fd986ea12dc7ec517386f20dd466d5171833a066405f516f805a3bb28b5d16b0a3945b619a8a8aa2d717c41e94fad871e3eb28b0c6d322c145a614b91679dc60c728b2c2fd20dd458e8008ebca2c31bbc75e515f859a2382811c57f204545760ba8162a2b70bd42f180df19a5456637386ec97370c145cd51579dc63af28a1c435228545560178e44815f031c057502185ea40828a9c2ff20711d5e186875681d70de407550fd881a43f28a8c02f1f050c8e0138f8285170a2c191510f849a443a883c251220d1186240846091a70c244695091881e424282dc25120b53cae0788f2a8e7f120439f4b85970a0a628a7c30f01fa099c030511d8456447231dc63b1d65453604b86aa9d5b1604756514b896e05a28a4c3171dc60a628a3c3ff063145161c280d50779450e14c8ee3207d42e61ba83d0844b40c411284e8a12b1b3c79d506b86fe3c0620583b89ae32dd485c906a9acf00e484a4d5b85f60aca077c0d303f603bc05c4cff81e20e2c06980ba98c307b42c74bef98c22fba183c30705dd28d651a86c304f1318667f8c6097072e0c1584cff99fe359a6a6c06f004133fe67f8fab0ddd33fe67f8d4d00520c5c16982f905fa0bec6b88d5b01ee00fc03081751e0145061988a8aa01f10d4807513f85de3d9e1488f66a27b00a4837513b800a44e60048048a033009c80c5137804e43560a790d49aef15842c54d7382f6397a67fcc61004a000c02986d30dde33fc7f48d7099ff31840128cff00a61b4c37791371ab600fc185800301ee01840ba903f1cba35dc3668d72a26f000c8028c608cef19b433b513585120dd418086b285cf146c1738269098a44ce1f08608a033054c80c4d478062351a812c38b204944c61798dfea25f3b5c378907aa25b00e428a512b807219ac36d8514816f3cc47944093816e024a83cd0790ddd44a61928352a24f0dd47ec4731825a147e2118efa8a33089439842e78a3e0b9c28c4b3180d202e228ac30116611446288851505dd17162cd85c4a24b156c0d051238aa21214890c1d70b0d39de1118e76a20b0944882511f8ab2068246ec4a711b944760ed911b8ad2069a31ec63d03ce38d288cc0df2211445e2ae858aa22b1a9c0d051138b363b3a888c2670c15443e30a85f78b2e17da886c261040d442e2e287050e8d3b162058122815f0de40578ec500a944262ed83bca20f16742fb51058b3a0f242fb41e18ac607842c8510383c2158c0d35101851e0a448534eab83ce18cc75550ff8ac2278287ec5ff01f2) (ReplayFast.packedGroup 6 0xc45684b6d89622db26b7ce611aee37fa47cc8f91f1d354e81280ed1f522cc41c7907b05f60bfc6a98d6f1da605fc10043dd87ba3e3a919cd6100fd48c62f883cea38b14341338606a37f2a948df8aa98c322aa28dfc61114dd2aa630f8aa88a9706ec2a58354a363078c8ec50f18a1e051420d41fd871e07f2874c1610169353e2eb8d4ea15f147c7175047861a148428d85fb0a610c1e1c5828f060d3dae1bf8f6aa077407c82e502786f21acc335805081f703ec1f64f21881a3c8272ace5507bd40360638f08a0070bfc83d4f7185ea4032354c1a1019a19f43544f6d8c8a12642c6464783ce157c323858e9ab712647304cd78aee104c8d84b6d8b723c42360c37f1ee2335c36043df851a0bc482143d987be0f641774b5b85ea175c8234051818e01425a8c5610b1d1a5e34b8168969b40ec6ad4b4384b216c2584c6d300a600148134a07805638941698eec833b00fc18588e080b7281c02d8add140e2d6c02d8b150056014c36986ef0cde3b5c3358e270a76152c0cb903f16ba2d0c5a68ebd16a2067458480c7157e053c02680490142001c7c4834703e6004406d8b2c96870bd4015854b03762afc0a78049167200cc5a18311051e2db41aa91c4974b40145a1419d871606640ce90ae97470c347b64b6d897a410a503cb5b00b6281a57dc03302ea425a503d1bf005e281c776900300a60b4c17f82fd0ce639240b2817515f62e945808ba295f72db457d8ac3212e00cc36a4ba58f222e94580c0f71da5281e5578ad915ea43c40a790e902ea05ec7698b0101ee281a8dfc47d0a9214ec22981b9035e11f40ae8435237e054c0a88ab8940f0c242a581bb140d43c65578ad921aa2b8a0cdc19b033a0a3c878522f897a0bd48214b5b80b603945ad5099832e067484c4ad185e648c202dc03115a2016c146819b033a008401f8033245e1b548028afaa45f45645615221a45e489a57dd2211631016e179828d03360674010803f0066016402d8aaf15c62b64013814f0092198c33086871c821b6c0968e371ab6108c58084591a8e12f4291851a95a300c4146819b033a00840198ad1164a009c0a780490cc61b4c5b38afaa463111c16182a6817306640ce80ed01a602e2917c5d902d548b671b817b24573d5c0c45229829e2ce2913c2f3088e13a2912c2d10bf9488e10b89ae95a7053c5695221829e2b0a90fc0251dd93eae7d586dca43b0a340cd819d243700c4010520785e60b0c9034e9185ea3e8249ec0251dbd1cd61058e910e6924d649e8213126948662ac85c4a42f3b5473f5171870a45c28cac08103be021a86dc4451f6d2e0e01f830b051e2e0c86d9194a42b002484450498e4a1bf426583a308460cc415441fd80d207f482452139dea3b4a908c03121d700fc185828f05862e0c4708ead08da119c87545ff8ca6193c2c485ff038d483e2d98f10a41b3e3c1df441b883611d2364c6830d9140ae815903e94f7111453d520b85e60a3407085e316c60d0477d84d705ca0efa36fc6df2259407680e8052a413175c2755207888e0a8a16cc2d9225948160159001a0023fa28efc3fb2059430e2598431218533de67b86df8dbe477a3ebc7d7024e1f7a901c5430bcd025e04b83589f8b05d47e2520186ae3eea8a1c02f228547fe17f82fd19350eb61d684f0a3fb0ca41aa45e186fe0bd420485d716d517462e885e09d1314f47444ce7867601ac04040b181620b5c0b44cc3998603140658ce69987330c0638d6aa0c708cc0424a0b824e282a0a1d0630286071a8bdc5d7081e45ea8fdc0c500ad3c061bf80dd1e0147e62de8f64a03b0bec80e51f789d247d617683bea2cf01a4068807e8b93459c14c454d8b921532736ce512319393e3378e691c9d035e06b8e6ca3e738d42c78561077d47c606580c519b147be1c882eea3ab41e439b86f5207d37366e68f36959f2b3c56681c6808301041a882c0a147102c8cf50a18346071a836c17508b241e2189c2fb06252cd62118b349f2b0b4c2664f458af615f43284f4383e202e275ccf5521253a1e1988e0ba0da0c5a6fed16d1819373e0658e869b9b47543674d7583e603148508f949ae31b4c3688d70970700fc15e4b6b805a0edc1de833101863ae24a9c03917050c6e8c38b6a81cb254c6e68d751a4a0394016805301aa2a2c33986d31a6e0cd472486ef01ee34bc3608d4306360b4c17d8f431a31254e6ba8dcd12a634926bac0e5005a35d46e68c13029e01345b38a8b014219cc19883350d16375c06e8082809b053c0268b669b9b195c0724d75970a35d44a9c0e5005a470454580d51dda3d7419882ff07e6101c1b489529aeb2e146ba475781ee1d5a6bac0e5005a47040298a8b01aa3bb48018f5d0ce619bc169840706d6392476b8d75214630926bac0f71e86373a678c1751cbd254e17c8e071bfa373470580f7204a03741dd90911e8a3b4c6788d7520ae18ac06289529b9f36e420a8dcea3db07cc85051eb880e3d728f4c6ef1fd1035617e83fb1dc102f606a80bca3cf0a040698122a3c703741dd4ebb9d7602128f0c56508a941e617f9078a3b70bfc8b751d385f645ba8cfc0df07754566815874e892b12542954a87950e3c0a86fc1a30021039607291a9190d42760b88a26a12f0c3c07b8060a0f312c427e501b85fe41ba80ac34901c642e27d3c02921a9358e17f9014994b)))) (q (q (ReplayFast.packedGroup 6 0x18fc2f689cb076a0da44e441018c1e06640cb86370c82192450189c3137227fc4f88211151e244c3a281011d9644144b149ad935a19143248199032e2b344d789b3136e0854480836f02222282566c213043a26fc4e0890302220dbc45149ad8332065c4d88213137914fe0c88b93135614a429f8b86934f06640cb8ef1134b06640cb820f043226ba29fc1910a5214fc29d81b9036e06bc0bd8181130a269c26e89a508fe16444d449ab832215140db86070a5a131c02d8b9316362e640c881b9036e05ec71b8181130a26b472b84e10d3226ac30a818695971d3c21890068cef2c2483f41918cee1c5c5c58191157240645914aab8966389238bc4c700b62c6a33bc1910e2e131c02d8b8715d62aac0128acb007e19dc5b24acb898e016c575921d098e016c8078b468e2f06445c585490a76113c56581af0372057438b816f08622652565c0e5159a2bd45c38b571e521b4c377874f16e200c40cd4aab80b62b1a38bc14f037206dc0d781bb02a22b3a0c8c5230a4e0642385c027029e1a32190c2fd07fe0c6475b83d08563152c1604191971613d407281910eca0b0c55f8add168e371c5b04191974a06445758b99158e009479484b31e2219cc2dc83ef215e2dea0c8c47d03222b2c5718aab155e0a2417d8039169a1d3c25986ef0dda402476a8e411fda1b6c81984131cfe166415887170aaa0c843854acb96f22b0c56b82fb096642646518aca96f33ca436986ef0e9e3ce45bc4ba5957e2b745d28b469653101c19d444b88962ca2628c3e3059d278e2d88f66921331442dc8c4c873703946854399873633e41ce839912110e6e4f189f10736244a67cccf9121547d65d381531895470e01691c0a1df0b7417584f09e630bcc1554ed1849e3b421e4c3c904ae17da3c3c7870041354e17190ee92b3187430989588ebb1d748834d4d80be032c0648c3099f3277c1cf89f099eb085461f495b85b60b7c1f6494b804a35d24a4c61712b5251e4a389490c22252a654c0430612470a61fc61d17dd2f3e17091f4954315ec2be864a8ceb2a8433a8bec954316f42dd8d96953f18444f947358e6a2a8454f413b892614aa03bc0771a9904de09d813696231674765817b04a91b7e26282ee80bf000c5e78c3f004a2c4467c805f19e63afc79b906f0186031c73482fd19521bc46a9405f987e2f3c0018b1119f2100402f8f311e11017e61f8bcf00062c4467c828d0186031c65480ed1f524094598805f05be2cf436f8cf51da60984687448986f212248c65201880616e48c65001a40240fa772cebd0de23b5c7254cfd87060e04589cfe11df52c4661f8003162633cc91d80e519fa2c4467a4b13987e40040014b1196262c449238b3d1dca48fc5f74ee5881e175c8f183311dc9491e17a80dd06160a3c1bf8b8d1f720bbc1a78b3299fb0bfc17d82fd19fa33d459e828f245e0392800cbcf004a3dac8008b3ca48b0fec76f523f87fe3b8291dc0030e9e2f3c6b3800297cf00a45f38f28a44b162c730855d09d104de09b8020a3df1064010513f84224492817c5a70c093f9619a922520dd3f661438fd8887f14a421f4e478622391a7e4c40f0bae0eea7e0c2e1205d1d1e0f391f28a9b154c5478fe50e8d10fe21f8b330ba61114275443f89da13bc222843f0a9939d673a8d2d029e306a73ac15102a62f5a726c439086236526a1c1f3199534ee29a8e749a6710640924d298a8e15041c84d1d804e393220fc01f024a151c2a0841f23dd2a6e2a38537068d1cd639a89f508fe27e239ac48509062a6a1acc1d50aa61cd215ccead00420ae404e83589a1f39cc1008069071e3f2265cc1bd0362055a5f0c6970e5d2cae013868d825a1a347174b29851a3fc47e045cd82a645f219dcc5106762f84699433b86760bd46288cb91a86343a19dd23b1a763c0491d8d3b06fe314465c8d0f005a0cc419d8343052e39a43788d291972343c91d8d3b16522cac072830f16660bbc147874f1a3913562e684d50bba44fa65cd23f1a6631445f0cd29247634ec8128cb917c242ec8065243897a0c347d952418a3a145c0a28476a47f48ec7b58d3aa2c345845b3523d9eaa01426a1c6571a8548ee6948be118a248e601290009ac742246b1523781ba135c77d43df88d60f7a90cc17f1c2946fe1c7838d1aad46261f483eb071247128b1c1dd22353f4631891c49d1f154c7478a8e9d473a8c5474aa9878637da552cfd1154a2aa45384e3b804e38ea5f5c14f02a22faa7e8c5f1237d353e17a8d4e9edb084c90c4d65851235926b5c1e71ed90cbe1c3832e950f0c345434d4b861e46221eec09b07b9026604c8fd09717016c5c541f7832a07da26bc28d09ad140618285009987169c1774c5d829e388a5f6c00318ba2fb40128d4b1ad6330c8b18b3c99872fb462e8d4b1ad6330c85d8f089a9703946a592371ed62cf291bc2fd07f60c5437786d318ba3ca45f64b7f870a00c41a08b7f1cde042470643c7878e2cf2876c4b1060a13f2661d0251985436e02a90bb8da63b8e37791bc9aab0c641988d5499f705449164c599dc60c5a2e4c02f086a17225f4c02721752cfe21f90da967b31645f4802500a62fa491b8035006e19cc3458f05004a2cf459f8cfb029e01340c48f4d1c4604a412481d321d948de3378ed717d223540a78cfa9f771b340078ad09dd312c47748fbaa46b) (q (ReplayFast.packedGroup 6 0x148c28b4a0f9c9a365a4dcc529241126ce4dc89b2939f273c5e04a0b870616841df49cf939e1a845e14a03805a2cd2500c0f7024527fe7838ede93a310c478f8e2e939f030c4e78bc713a2281c5e449d185ea27445df8f6b240a2f124e8cf5d01aa2a2c1f98e591789273e55b8ab50186273c4dd8f91179a47ac5df49cf9792195c5df88111ed645fc8ef8bc4939b0bf48a349c9952a2a5c30f8a6a938f103c88449bb9a9e14a44dd49c585fa0ffc76f49c39cc235dc84f49bd85023c824ddca7b20411cce3998b9a91c33f9c1aa433f85e20e041c18d5705460cfc17282ed0e4e119c210801711c126e64dc8a210c22287a4dcc6190c2a28f24d9ca411446187c51f49b1a0c602024d7c38105ca2cfa4d5cff124851b061bf84090d820eda4d3c567068d26962e785df1ecd267e0148e44930f06f40d8815c930b00b42f18b3509d10f961f290b488bf04d427c845e92c7093c76780e70d061af2482c37f22311f36018800b05be46fc15347c981da03447d48fd716611ece319860682af166c768413983c604e40ab447185da3ee47e94043808611c447047ad82f6439a3aed22b1c6d1d4e7cb8f288e5f12cc15f466d805619b471c4717a2563ca2384cee700a517f61bc85fc8d870bcc0188f31065e112a35fc33d01011a8620090dc8c5b00942008f468bef00041b384868a93079c2c6453f8ac2318204ec09d14ed13de1a582d705a60fec29f8709079e13dc7f4900b055d14fe3798fe88a7716cc859449380b62d1a227c3b1068d0e561d7834686b312dc18186ea83732c6c02d84c702de06e213cd1350cd506e60dc8b230e2e2c94218853b0a92113c0568a3a83731c5c56c8279164a065c015835900a619cc1f78e2f141602b40dc81af02ae26621accb1b05862c6480e8ab884f32c9458a865715b1094601f830b22bd06a6187840b01ee3d220c8d0a909260b02056c191015906662708611105506460dc81af02ad0406139818a815b04040568191029e2b1a0c8c101015a064402d84c70a5a06a406e819100b6131c29680ad020206a4847819100b6131c2968101015a06640cb817306b2245c3208a0e835306e40db81af037606a412880c301b61a8486d8ada84a306a4569805b06b209e42d991b70e5e3d541288b6715e10d660a78abc84f306640cb8281047d09461f786f5200506a62a2853b00b6131c10485ed0332065c0d48173022a426a0d4c5450a7608242f68173141d04060c88b271636016c26384b10a5a040412883ef0dea06a2128c4cd099616fc2118b1f1df610e458a41a9a07e2c6a080c05f211e0a0458f80db164e2c6c02d8199032e08fc2d991b70e4a1cbc1f78f550dea2b640298055218e00141ca9088815b06640cb89ab0c1e02b4080805f211e0a0458f81a9047e18e456c8251018e02e458142518332065c488890112060d6448241a981b6017a080c191015a2c6c02d84c70a5611f44d5820902022c6c02d84c702e102b64d581910a7e016c263852b08fa02b40d4820902e604060cc81971312261c1058213131626e408041a98352036c0bd8b408353016c26381b9036e06040b78984815b11f402d81a9096602b20d4c199032e271c73c8645020206a41098215120106a60cc8197135e087448140ad88fa183c0cc8197015a06a44de89af120618dc32286410c9227144e089c3137e165c2a98a8f073a442a0d4c0ad08fa016c307819104f21afc31687ad0bee06a41288e8f139a18dc500462d8c1e16cc320862d0c7213343d989d1139a1c9482d8a8f22ee1d722fbc0ad032209e435f847d00b6131c3078199032e1eb42fb8a8f0e8a1b0c4b1898a8d87183c0c882810c6e2d04361816d133d1b0e5888e371eae061a2fbc60f032227343e486c313fe0a0431b87530b362d045008ecb16223b3c2fb81871fb61a623d6c60f0c8a18c432189d113961f343d687528d7f11f430786bb0d7e1d243ad8a8f0f9a1b0e4e686410d851f3630786450c8626e44e584011ed91b0e30789cd122227fc3248f6d073a27ba13cc19713620a0436140ad832206640cb826b015a26bc13c823f0d872d040dc81b7032e05ec0c089a084f3091c307863f0c5a18e44d989bb136e075413c86c30f5b3b2c1fd9106815b09ac23e805b0c1e072c3d6824704f21b1c36186c50d4e1d2475a8ecb0e0a2a3c05685b30c5a18e426687c914021c9482d9177220d02b602d860f032206e40db81af037606640cb823f16820bfc4d286a11eda45c43e68913160a02b481a49a5a23e1f3448989ff206a190c1ca89f08f5b06644c4826b033211f43d6805b098e06640cb8963847e05ca3d6c1cb0c1e18b431c89ce8a7f26ac30781910332065c5c9853f171614ac258847d12c609ac4d289a7138e000c847823f16f618b431c84cd0e4a1eb40e589c9139f27144e08ea320a527260e5824704f21b1c36187491d962a3c3e48a01224e441a3d6c199032e1eb44d789b71376449c0ea90531d9a441a4e3c199032e271c1069222938f06640cb89010416240a4d3c5450a76036c00189a701ba17b24d2c96304d606640cb85b3134a000c06d823e92c7064429f852b1356258c4e484a50c8a271a4e4c47d0006183c0cb8281136227344d6c1cf1d1d258e4d589ad12c626e63228639139d258e4d5853f032214ac4d6820908fa151429d8199032e040473c89cf139a) (ReplayFast.packedGroup 6 0x21c41428619104521de147847d05260b24439877910ee2444239850711520a3416288f092230a341478875090a21a4510883690ef1de443982c908fa22a4488887511c621dc30e812110b92446149828f08e60a4c147813d0a0e1f2c3e786110fa11de623e8293051e1de423b81b31d4d24363e786150fa1214610c884790de049c3e7477990e60b243bc84e10fc11de623e82c9115221dc3bc88790c2a398c4124779859221dc439847d05d60b743bc88250ede039c278477991520a44147862110ba279c6bb8779108e0d84428890187b60d4a47dc11f00fd21ce23e82c905260a3c4398477036623ac47d887a91fb07ac47548fb8b0a22a2479c57d0b3e3d9a240d1b11cca354a164c47d02b60b2423e828d051e23cc24082c5106923ce23e828d051e0b143db42c991e611f4229828d051e23f416488fa91fb22a42c287ca91f7120c41e48f7822a090a479c47d02b523c641e883f0c2221023fbc7f70fd923be47287ce88a70a4c146855f08a523b641a847f107923ae17582dd1d1616342af84e891c7238c43b48e58f6a187c3e548e390ea187c41248cf903620f430f883e919b049c40148cb90fa21ec30f8826918f231c43048c9822e2192463c87d0c3a21ea462c8810c3221ea461c8810c2a21f2460c49f107502c60f980b0917f20f445ec363106122ee3b9836f107922a645488bb051e2eec0148c8b18fe435419d48bb915200b4009801d051e0cec45d8b670ce6302c3458a8b029e013419880a11d7522ee454833b1f46474c60b48a9851a31c4146833b051e36147638bfe914f0a3c14682c4914720c4880877291430dac1b689ee90872114425877585220a3c1b783630eea429c421489d8f0a202c10a882a8dbf0c3c1c486de88970bcc225489b926a082c10c893691330e1474848978a72480a189ce690de20c4a183c355060e3d42449c29323dd224604289b122050aee16182ba8bcf167c2ae862b0bcd223e308859720b1223673d836b06de28ba3fbc7f70c3e1fd207dc38b061e03ea444c36b15151a4625986908f1f08d48b1476f8abe35aa285ceeb00a9094e33d911281cf18dc08582530b52039c13f91c50a151cfe661904a8a1718dc12f857d015a138c28590e08e770fe41fb8ce28c4b166c281c0a912c5138e7e1806084a7097c31b8a3b01ce08b4129862502de138c281462584be18dc51d80e7045a094c8e486070b4e189238dc3c301d11be60e6911e8d3f097c31b8a3b01ce08b412991c50b4e1a7a129c11b04a504c605481308d531e043c181270f1d1a7e31b850d2392189629684e31f95163e0f3858e826302344b140e784be18dc51d828501ce16a42d38543022a046c08581b5024218948e48131061e0fa4177828f1ea118962d385a90a161a7c1778253803a004c03f413189c614b2073c25f0c6e28ec73281150236042c46c828503920484755826b0c12471430383c320ca141c34f80e7119604c421184dd1d3a334c12986f9152629644a7897d15460e74312855901521aa237cc6f90e36085410989308e372fbc5f685b90c3a32fc4bb80a912851be64a8897f149e28fc47946258422084c4a8425393d626d44fd88931121039e12f86371476399408a811b021623648e286070d3e182414281c902423aac073825309ba3a747508a5d14a21894463888d112e233a312c36f14b5094e312825312d2049c4b94253826615dc27a86f914ca29544668a470e7e064c04682528df31be4529836f11791be6099857709ea064c37c808d06de297c522873f04a7094c38d46f9826615dc27a88c911761dbc39f82530a061c7c1f186b7012a2312312c8a3137e0dbc4e040e784be18dc51d8e65022a046c08588d9238a181c34f84f50c1241941e18285039206d40908eab0afa17c4056826b0e7618940b684e109ba1be47b3850307c6039a37cc60911b2181c34f84e109ba1cec1e1857109ea039c628889881cf04cc37c824f032a15dc444888f011a06b434180e7015224fc1b2894091333e84355488f91de223c47188ed112f187410e8bee9113230412781950aee02340d6868301ce02a44968365125d1be609985770e7e1c7c865808d012a049c45f469f89c605c2312c24f032a15dc34f86250df224444d488a9026a0234716913e8df311fc37c888906de242a37cc21101522fbc02f8cc1031e148c34d8f0517da000c76a86f5063a0c5c30e8f948d3f240445089b7112e2682312c89317de017c0c7869f11321be448889ef0c4a02a41ce8a229133224448588a51346225e09a88e89127084410989131d3a2432448cbef00be18740c7869b1daa13445f684e109ba27da39dc73b12c2257c1b788928e77224444b873b113225ea39dc73b12ea226626e81708e77226447d8e9d11fa1cec61f489984222fbc30e836f11323a7444e489792de25ac4b688f71d3a33d44b84891824e225c4b7836f12d504c630385070c1241941e191c5119604c44be889b06de25da098c13113d627ec1b788a68263230c0988a9d11d6292c51f894c8263093c0ca8891149a253c4788131042202a489f808d160e38b2448ca4111ca22441088bef080e000a520ca4106de250a520c8e902620dbc52448c39486296449888c3147f04c447448cb9196299c1b78a609477076c11382849447156410e86a89443126c16249ff8b7210144ff4a1f897a))) (q (q (ReplayFast.packedGroup 6 0x60c027826b0292082c3fb8779119512063d788830c462192105c9e70e7a35dc009801d01090526454804f0026007424984a10e7a35dc4f38084809f0564454828d009e2d645ab8d09134a09cc6a4404f827a22a414681490416065c2b4804f09023d9c2cf87588927186424787ea89032c5c1398b2e809f065c135814b051a0b8c11a89a50afe07040e2857d162e287c0c0804e841704f4105828d0902269458b814f1581082e09e88a9051a082c164814911520bac16e8293051a0b8c1398b170d2a0a3468282910806269c0098291003a0a3c0428087214e044c431884306be213a240cb15029e2afa164ccf3029e2f8a105cb1504e62cb209ec481027a05262ae857b05d60b74149828d00260a44171801d1c6a358475981af0d2a46aa09ec14909020b2409e8159098e22a417582dd05260a34148828f0926171c82b8e1304ce13b425690450a321e3c105862310c20f6c429835f072a2122105c86d10ea205440284130396082c2ad865c8b8f22a409e81490926171c3c087cb095220f23c0c6190fa212a442045c785d60b74276848f10f5124e0a484811152136c4628481027a131c14682910afa167c2498eb08293052409e87b5104e1476254881a872b159c1ca4481829204f445485c7090112864428615110512060a4813d115223bc3e384a50f6d0b260a4813d1152006417182c90f6a12043e7890d0c421f1c3df852312360182240c2c90f8e0b242404199905220b40cc8826891f187c30c888709c22202164c149027a22a4164848f0fda147425087f68a3b22a428e87f90afa269405687f28a3b18643f984a70fe9123e1648149027a22a4175828d05c6123c3c0879b0af6129c4d2851d162a05ec5ae479b85260a341478759104e20b405685231d5e269441284f916bd1e06263828d0afa1dae24989a48eb31d6430c887b09c21f9a3acc88109c21faa247c149027a22a400c82e3091e128403087130e46220c311861910ca246c443472391521ebc30f861512362212389c8a9105620a4308861d105a246c41045c78942232c25488ce89430bac16e84a7094213a2131c26300c10b26454813d02920b220eec01903b90b2600c82e302d6171c38987d90fce188c30c87dd0fd6078e70e8060829304f445482eb05d20b74148814903c60b243918285038206dc12f82590b623ac427484a9094e23c2247c2eb05ba0b8c291851b091e13a2391c13d02920b2445482eb05ba1c8c29184e909420484463472384f63354242471385d60b74277849d21dd0b260a481e3027a0a341648285045e1f940568523134a2c5c5af8d7315bd171e17582dd094e12842764559822a01fa122c11900fd077617180608293052424087c6829304f445487cf0f8e148c0a487cb0c2218743e887bf04be181c305891b0b2a16ac1e183db0f361ec43dd809503ba07941b3876a83bb097c14281190412140c3c04149827a1f1c3e78159098e0bac16e84910932079c3e184f10f82104c2aa843d0e221d640a481c985920a120a4c1e7041208b411087810f62166c2e3839f16a21ee209ec149027a0774122826b0391091645488cb11fa1f1a0eec13d029205641468d0916ae2d6445489a51a9209cc0e4c7c703c6209a09ec159051a34245ab8b5911521c8c09e89a509c2352413987d8827b1c8c09e90ef08a622a40ac828d1a1205240e488ef03ba1f6414682730f5e352408b824483930a343e7882b03d6077413988831a92188c4648244827b1c8c0a481c9027a05641468d09098e22a426e871303d607744718559110620ac43788070aa609cc209865c8ab3052439184dd0e2607ac45485590f5e20a430e88208f5f187c31088628ab322a4391814909ba1c4c0f581dd02b20a3468487af0ab11f563be861f0ee11ebe149828d052209cc2de88290ffa3654308821d042620b43c2880b076215c4741455991521c8c09e814909ba1c4c0f588e303ba056426387af1046104c3fe81c90ab219723d7c8a900320b8c30f8615110a43443bcc50d0a5d1c4e0a481c9027a05641468d09098e22a43e188ef0f6a1f3c3e0873d04e6104c2aa87af0cbb10f4389865d03411c8e0a488a903ce078c3e584810f9e18443e880e70292078c3d5448189c21eaa0a4c13d02b20a346848b5716b222a40a489a51a9209cc39184e10f561f643f08481236239946d287d509f21faa391c8a902b20a346848b5716b226946a48273104e05641468d4905d20074142825d04b203046a18812829322a417582dd029223ac27788c711960b24009801d1476046447d448580320b8c23bc10b00c105260ad88a900320b8c3e7814911de1ed42c6890d0c4214d47e88484829304f40ac88a90a5e052428687d10c2604843df4149851a2d5c5ac801f0032052439142c980320b8c12d825d00c104f6149828f027a1f1c149828f027a0b243e78477028a11cc22c88a900320b8c28388790c26121686887be859311640ac828d1a122d5c5ac88a9134a24bc6a4827312210566439877910ee13843f3887310ee1384164847d05260a3c434848502b21f84283847282b302b445488790c32244449787c302b2354c297415983c60562497c293051e15fc23b89a5125b06cc733487985260a3c43c813d0fa12446149828f104a04f43da486989b602b44548293051e21a42bf847308ee141c4d281b3037a) (ReplayFast.packedGroup 6 0x232c28e8131115216cc47281db0182208a0edc1270fb208cc3fe413d835e0a34454804f027a19d40ed8233044e22a408b87ae844f013c0f1822704b721ac4018127048b1f1c46d883a845f0a441478900844f013c0f188a9051a434c2dc88dd044e283c25287ff024e1eda113c227094a20d2113c04f0a61076e454804f051a076c0f182270fca434c25385b91c9a1f7a113c04f03c61eac6b087d683b722a430f87e6827b06bc09e8227009e17ac11c88a900320b8c3f386230c321f743f581db0fc9089e0ac87e8844315b422a420b8416232209ec13d0442089c0f68ea7107e129443e4227851a0a4411382298ac20d1a113c013003a22420f1c293051a078a110c13d0fd1078e2af8454827b06bc02785eb046e08e42ae81e30fca39ac09e41e385260a3422a41af835e1e540f18d610f05078e009801d033e01fc0d7879513ce31842af8793094e1aa20d7c1af02621e1402788a90c3e188c30c87970f1a1e6431785670f120db43b4811d0f1906be0988785115200641718199035e1e5431186190f1a1e643c981dba0ae078a0d7c1310f0a066402788a905260a442bd81af0f1a186c3c98799038b02b42e885e6835f04c43c281990c761da41d7878905d20b74148828f23e606d47a883610f15066645482e905ba004c00e8797077e187c3ca853f246504c6090813082db0d844294131833205b4098804f11520a342f5867510f9066606e816d0262013c45482e9051a004c00e810b0236002c03f8d5d032e3a5c430879310261e8c0548ccd161632ec7b385bb10fa167c6b088810c2e21ea0b6c13102da089c116822f1152004c00e807f010e047c29f88c682db1f94098c13102b3013c0b741318262056425287da82b305643f3811b02421db41b787dc82b3013c0b688a9024208bc07381c882930f8474641318262052402781708293013c29887e4827b1f5c3d54131822a046c090804f002622a400e807f04561cf429888c6809f22a41468159009e04c46c5813d051a2d5c5ac89a505d20b7400e8115021604841de80bb18d636546658405018e1e3209ec04f027a046c009801d23b204540ed807e827b12140274131829204f40d7804f11520a4c1488131044243bc2228e8303c904c60988149027a06bc0cc804f115207140f2c121039307240f288670c2221920f2c6170c3a221a0e4c883110a184c43141c5890a0ba434f88f682630524104813d035e066429180ad009e22a417582e90522089c10f822921de126c0e484850302071408d8eb10b2a16c48e483c301ee0484098883f0c3a1f9a098c7a10f1a203c098877683930bac17482910382097c12c85b11d6105260cc8523009e24b48eb8484827b0664027813d09c2136c0a441af833202b4027813d0af61dbc0d784e1134a440c3eb41af809e079c0e48199035e013c3b782eb05ba13c4252852305d20b8c116827b0e8e1ecc085812107da37dc41941af8332013c3b782eb05ba13c417481e50442039c2d84199809e0bac16e819909d211142c781ae83cb079c17582e91d562d0c14241af85d60b740cc84e9088a013c0f288a9118e09140d3811f035d091617582dd09de08b411388a9118e004c00e88fa83cb013c0f281db035f22a44638013003a09120ccc7e5009e18f4027822f125a04f40a584e505260b8c14784ad033211ec7fd825b1476200c093886a833304f40a584e52046013c11782eb05ba0a4c00982e3003a097c2cf8a3b050a06bc0f286951ef60212027c04f104e04f4027857f1052075c2b988a90b8e06641378159098e138426e85231056208c389861d0a9e1e7441081dd0926471488888250b560f6c09984131016207c21e81950a3115fe137804f0afe129440d457f8af615fc263828d0ed6013c13788a905d60b7406084e884df0564146813d04de053c5fc45c7809e1f622bfc04f02d61f6228cc24f0e220254358449385260a3c2848e0e891f000c0f98cc6869b02a465d426f851a340c620828d051e45646804149a23a1f5a060c81b04de127c465404f82b222a4146826b009e052468480c1059309bc16440c1851a0524454804f21de0bac16e84e902b234242918d0d1a060d34679813d02960ba400e885109261464881857f11062194247891b11b2205c06081f3195515fe454861f041e128446c88148a3322a44038615041e202446c87fa892718841059103100d0d36146828f1a020c0c620902d080a0ffc682915b1a0d09be24d8499119d05260a4804f115209bc4618493094212941a644918922221c30d88648923188430a8866869b20fc30a884084df0524027826b11520bac16e826f09d20b2646088ca84df052409e88a9009e148c28c849904de188443781271ac2201a137c04f029204f42918519115209cc135826f10ca0434164426f829204f402785230a32126424888a904de060c0e88159098e0a44147857f0fe2217442d91c50aee04cc2aa84130b2a16ac21e880f0e1e065438a86ad0cbe1184045834d1ea2213a2bfc04f029204f42918519115209cc135891b05933584174828d003a045c05d82c91c3208fa28cc8a904e6060c1358293051e1fdc70991c52222238c2ca85ab078604cc10585190f5e187c39183db102a1e9442a8117012a140c3ca45199106205c4328117021a04743cb87a711d21dfa105c6210c46220a0a4c8a9027a)) (q (ReplayFast.packedGroup 6 0x44c11980950b260382084c833019e20ba070c0951cc6129c3db8d61024e1ffa04ac07f104e089c40d407f915201fc2f88615032e230c113883e80ff01fc44388a9012a1204135888301c221bc467822f10ae232c146828f06ce0d7c162877f109a12a403d88ef024e201a070c8a904d602544678095115209ac465828d051e288204ac07f012a20fc24f88a6812b01fc04a887c819f004c00e853f16a2033c35c409580fe0254252883e812b01fc39e883f11b6211c4034091894a35da03fc8a90c4201fc04a80e10122124409891c50a6a3b2409a409181c201fc04a812f029204241138493108208bc8e285350b2a16ac6308ec90f6e20bc41a87731062203441b81d10266155c0488579063e065412390aa82130524084886a829322a42af8c610226230c424877b045e05b2070c07f012a22a40ee8193025e066407088c3044e2102070c2eb05c60a3c1178149123603842ca81af035a3a54089851a835f0b8c4538227092e0b9a0d6c4f510761edc4178835106220342838557063e065466b88368333236c42080e10a6a3b2441d4193915218840cc4135832604d20ccc13111ba066409ac1350226216a0ccc8a90262064e2528832826b1efc39e8127100104be14682910ac2033c0cc83468227126422941099076236c3e38d611199033e1468291076208a205fc293051e20dc75787b6812b22a430f826b00320b8c3ca88cb032e025405f88150b56471403040bf915209ac05f87d51152044c24040bf832a09ac454861f0902065c06780950f4a092c46581d3011a02fc35781038206141c28688e3026a1fda081c12f11520a4c147847b11c604d409987f711de099c66a40cf9152232c149828f0aee15e447188550a0e11ec1ed81bd0c1502fe454861f012a1e94046824b032e09ac465868103ba143438d9110812b22a4081848080ff22a430f826b00260074061821b0326232c2408197017e025403f8d5d010206bc40a824702121e9413483e1209e033a084c28d052202a41298393068d025606188a9032612040cb80bf0436187c14781090f4a06b4125807b229a20140ed88550396447c40a80950d463a3433f871a835b086c0618013003a021c42581af073e205412380a904a5064e0618013003a064c29f8d61010d064e0618013003a48ca067c8e3032615dc4548481032e09ac46583310436187c027829305220e4c1a18e83102a065412381db00f61df40e9825301521e9439183dd0a1a21543fb8091026a06b433e8a8b019d076e10d80c300260074402807f0396447c3518eb502ae04243d241938aee22a40cb848104d6232c30f828d05220d1c0af856f20a2471440288550fee064c0e5911f049204d435186ad012a1e94070c269226503061b08830809f038402780c10186004c00e813d810e14fc03f413190fa188443040e19ac2013e06080c3026222a4070813d105220ac308861d105a208405f8e19018204c4070813d105622a4414804f051a434c2dd85b50b72187441081db021a1e720edc80b015219ec768413d8182030c45480e10902065c05f8e1903b6038406080c3026208fc09e41db8182030c45480e10902065c05f8131009e06bc09e81c582de090209ec0c1018622a40708481032e02fc09888cb00320b8c09e891b0a1a434209ec28d038a187c40a813d0f4907161468817027a1e9a0d7c293052219940d28e82817f0ba400e80bf029202ea0cbc4a10c3e186444340e181c206bc02780c1026222a40cb85eb046a071430c87d8832f065c2b488f3003a030c00981db105a185c41083af01023be411a87d883b7065c2b488f3003a030c009861903c60ebc04081df034e07160cb856911e608d43f541af8182030c09888a900260074147808700fe159c8a681af075e071431181e310c215f42cf80ad1ecd071640f8363104106be06080c3002600740438567051a0a441a3415999fe3a3209ec20d0699038606080c3026222a4009801d1052038409e83af010e22a40608131105203841d780c30026007404081df0ad205640d3413d851a0a444d3804f0bd6030409e8159846a1f9a09ec0c30026007404340e18186004c00e81e310c615f42cf8245015a3d9c2b386a4818303040d78159027a0384881413d82b204f406081af009e22a40e2861f041622a41d982370ad23a7c0f141c5809e05bc3f34159818206bc02781db02b21f9c070817082b3076c0e28423047206bc06088a9027a12041d885710262013c14982910c3e18644438e8304de056411e426f82e21fa211cc1db027a03040d788a9076608e443082458c4621ea11cc8a9027a076c0d780c10766078c2be83b5009e0a4c14880ad0ba208e431181710fcd08e6422886306da0d7c3bb9101109d078e0f188670c32218a0f1c6230c3622120edc1c503b62334027822702de1f6a0edc24511ba089c3db41c5827a03040d7804f1152076c149828d076607148f0885b0c4621b20e2c293052215ec0f1885b0c3621ac0e2887083b704f445481db10de187c435886d046720d4113c28d051e129416241db91520a34027845102620b2209ec13102b21f62060c1af027a04c4060882b009e17ac11c87d8818304c402788a9051a03042288823141e16e486940c1851a22a40278675026203040f18823044e076c3da42278956206a060c28d1152013c33a85b30262) (ReplayFast.packedGroup 6 0x1de0098076844f004c723422180260ae210ec0131a1d08660098fb08417004c1ec41f9802648ba0f2c0131f6d078e009851083bf004c78541dd802616820edc013208507660098e3e83af004c1774021802600820eacf9716cd07462598ef31ec238820e7ce411daa39fc5848fed1de641cc1cb817904a5072e7c0851a839305ac27641998026148c17a8e47135e06620d7c2fb035d070e16a901683833d0c0b1412b8862054409541bd9fc2351a0ddcfed20fd06be8d08316835b108c68e41ab8d2e040a0ccc16b2061065e139818e832b44bc71d418382ae388a0b6c6f71d7905660658b3a825713440958219031d055e2118d468293074c51a4147862e1bbc76a872e827b05ec0a7875c826b004c034921a826344b4371866917d1049e0688b308233099c2898e7c822712fc7d98a9a821315ac7c240e198aa0e82060c0e51a0d02fe6d483f51b5501163a4804502b206ac830409b86720ee204ac0130282051c010407f8026099c0a140758c5639f202ec013059e330c304404f86960f3a00fc151185500760a781531a690066140865280270a3403a8013003a013c206883b05d20a44171828f00ba18c400c90a72159004e41d801d009e01fc1a480130c86047409a8772802701fc1a4883b003a013c41988bf0c8a007c009407f851e0a448e5401d803a0a3403ac28f058d017617482e301360f9a00fc0ad003d007641d80ad012a0174009801d003f18c40ab807e803b017400e88328027206c41988410026007641e88bb10660a3c1b4882f229a22f200cc8bb1065004e30d88a9003e004c00c801d0c7220fc05f821b04321e1c3ff80750ee601f41b5882e817f186c4548639107e02fc3b18e990ec21c142cb8e1f105e41540e881d30f6e1dcc25390fe817f443c07083c3078a1e7c0988830812b017404a80bf023620ec056811311e502fe04a805d1066210441d86411152185c31e883c812b20fc04a80bf0c6e20ea05fc83f012a0174419809b117e191441d405d907603043db80bf027a20f40a4860f0c9218fc31a881b107e21042cb8127093a042408c805d0fdd052606087b7027a20f405688a9012a20fc090881b0c3221044798567032904f632188dc82130254307854f05260a3414887610e0a0424417856b068e11341c984c70b810176148828f00ba443a093c1d5012a183c2c18291051e20d447681590e8a1c54765845f221e1fbc02ec3c306a6017441883cd0f3d0306060883d024e04f40a4883f0c7e22a40b68121103505b630c81831082415c3f74149818220f441a8291051e025430786490c6a448c40d88410e8a060c38a8ecb0fde443c24983c3106e0d4c8e68460827b052441f80950a9e183c3248635103621040c18597049a1fbc3ed849309ba20dc09e84830ffe448410c854d0e8a2e2476584b10be9049e060883d03ae007c0098019003a049c0a4883f012a192431a881b108205b43c38195051a0a442b5844e82db09342cb80950c1e153c149828d043609dc36386c50e921c142c3888f0b8611f441784c7089905262b2816c824f030441e8835032e049c0a4883e824f075c00f80130032007404a860f0c9218d4891881b10821d34093824d1d321ffc13b807d04361e1a0cbc0c1107a0656417810986be0db445140c187e60a4414786430212025441f863b1c6a1dcc0da8f510181064e0f98cae82db0a4c14684db08a9044e2b3855d022505662a8847f0b0d055e2ae88f282930a341488394827b0a4c1468220826b20f41b38830826706d40e1815c8227210c089836d06d6218a089c77702261df204dc2e905220b8c14783531ea2026c1f6413185220a3c04d835a823313e412a407f80fe0254415404183760102089c3690ee9044606f89c6820f1024482410385120d62073c02d0531038630983c8819f0bcc7c640cd86520f92021c309008502562d9809481533d142ff4041836a010204ac07f0152033404a8821104e033c0f6881b094a3a9a067c8270ee2033c1b5881c819f024440d4095819a01fc05480cf012a20b4117881f023a20741b08770819b02a40668119019e0074009811f01010336054809505d20a44171828f019a06fc0db825f04ba0964070827b10ce20643d483ed0ac60d6c404885904260f1a066c0a903ce0a14009801d019a08b451d813c819b036c04a80a9019a358412140cd803a1fac0ac8130815322a4083861d012a01fc073882d104202a474683db103e0d9c08e8770815322a4083861d00fe039c410810d00fe039c45481070c3a208408b807f0f3a202c2cd8785113a3b4405486bb0d7a1a9c33e80cd073e2074081877100f61ff40e7911e8207093c0ca809500fe20b445488cb02060762073c8a9020e187409081c9118e039c3ee4107812a01fc414888504be041c51d87e6820f201403f8829020e0874088410780fe20a440281210226041c37c877c822304543ca410790c601fc4148095110a0ba400e810702221e9405d8795073a04c40fc88148263097c752411380fe20a404a888504be0ba400e86a31d6a044c3be810702221e9405d879502ae3a9440a4113814201fc4148013003a156204ac07f115217c404a81c9022618440908828825f445476841138be222a404a807f03ca20aa070c2eb05d2070412c89e2812b358445480e102260254323825a822721f4309886081c3))))) (q (q (q (ReplayFast.packedGroup 6 0x455c7c1430d9e0a3e02174c459090d0b8e0b584ea855b3fa46e2428f86220b8a10ec0d1043a0da20c3c273030d09560a88bb482af14942ec89bc81570de40639080808f032461b400d851e055c2918359008e019414484bd188a2ebc5758039004e2fa433186610dfe390436886db1e6e44b46328c8305e6111c913830d03b244c42d98c3706620d141bc8255067217642328c8b0a36100c0ba800d074a02ac0b1428f808e0a3a098c03902610a3e0328aeb03320a3a0edc16b16b5011e023815705ea01941568bd5097a0ba433086db225a076a023c2ad037206641568065008e340c5ea83591f563afc89680c706b5011e7c8804683b7076c69040478a4612f491385b300ca0ab45ea802500720d64029866b0cde19c436d8ed71ca244b40238d21204a32bc1b1c0c709110ab61bb835900ca0ab414a8fa321260d8c3378e6922a2066460842ad86ee0d6417a8065055a12f47638bf31f22056c16e82cb03b6303c113834b07020d4c4e9437780ca2d9c33786711dae39a4728922906ee3cec5f943778726055c032844705e637fc1988523097a489c2d980cf044e0dcc1d0840302d6176460b434d869a37fa1b4c0ed024d0d8e5a38fa3158d0d6e6909025195d0d660328c8100ca347c7638c0c869b0774797433980260932174c0650672348a0abc15700ca0ba469142e382d60bcc25e8f7d09da13c429282e2868f100c8c642e982ae131c17480650cda2f5219cce3917a9055e19c84c702ae0ba219cc4c705d2019419c8dd522da362a19cc4c705d2019419c4157855a01945b386730d1600ac16e82f302ad0ce67d2832d9bfa2fca194c391083e0cb4010431f91be0d4c189c32903ad0bee035806907210bbe69481d685d73f8c0eb42e9851e019464342e797d6017a16ec2dd05ce3042147c065188a019464282ad05d231941798baf1a8e00e45f48423051d0ba67198c8485cf0b740a88bd485c707742f442dd829e054c69142db829e47d2162c3731f510ae636983ca84a7031c4e74215842a094a0e7ce411daa39fc8398215039d0ace25e85250a2d097e17a852504bd0a8e1c78fa884df0de41d3425b861e0dfc0eb80dd08e23c0211bc4c104dd08d625b919281c3089c1c18381037901960329013046e019411a8401056645645d582f3055a11f41658ab30726131c02d8ba702b605444ea89d901c214941138bbb08223fc42c282a31aee276a070d15900ca11f45dc852f01c210345d94259862206240ba825b1c2908d6156806508fa0b2c8ac823717620bd455984c700b60964113823507060e045d9835307f60d2c53a83ab05662eac7f082a285670c4c8a84259855a019423e82cb22b208dc5d882f51566131c02d8bb908b6450c67b8bab17660c3c1bf8fb3097e407c23982a309a629f211bd159176e2b2c03240e78846039a0b6c407185d051e1a0909080cb01940a3816d0e9e359c5d341afa0de32320a3c1af00ca00bc5c2816d05f63e9c3a786f11dae051c8378236828f2edc5da8147177108e68378c92839714a48bd4195897a07220b6d1d300cb0bec032819503964564627816d188e038483d8c490dde409411c416d974e00e40b641cb832a31048028bd0832b456403291a3226e2ee2070c4f705f6100418a86ed0512449a032d15900ca0ae45d5406580ca312c5d38039004e0384623816d8a2a3dac62440e180720bec144840120f6145437786ed0de2312437f86db1dae0acc4a9902508b230c43ab83791ffe0e8425785b31212148c913406580ca03846478195192e2e341a4816c832b0d2c0b6c2db1769038617d8401062a1bc476b8e3b1769019615680e105e2051c032816d171a06a41bf84150816078c84b803b0d563a047a8416da26e2eca0a3c4c700b60662032c4f505f60b9c5588aad176e0d2c1fd83190dde1bb436d806481c30c4417d816d032a051c25e852305e6111c2748fb30b660dcc0e58bb1177610047ac80e12071072e17d814f1c76199c3308f050db60acc22c81ca828f0bec144814704b106560ca80f70a4e1d5c3a182dd150e119416f82ed07120e1c02d8259049a355c2e984e8832b0bec6468195176505b61e182c508222aa416e816d0a460bcc22382e285cf0d2c16d42e387860ab41a58f59151a44a454442c58a4e0b74162816c85bb0bec1448147a26e2ec45588aad028d0b6e17d8e3b1ef241c216ac3492461096689b8bb682db32445db816d1c75051e18b814704b10b3e06591f885933d3c5d142c5897a488406742b9a26e3102157c37507ee439475e42998bf2355a149c4bd075a089a0b0c16103110a462eb8aa113750a3e33186871a390a36228908a84ab0c3400982550bd211947f540f985be0b6c30180f907e109de1bc85bf1ea509be1c481d684d333f4113419986220bd425e8523044e2a140cc423583f22eda0ccc19914f608d212fc4bd1f3909768528be884b7038c8b542598dde390476a84b31c5e39fc7798fed20e63ffc21484370b6e05e41bb853280cb0abc17d82891fda0dec7208ed505f60a248628e7f09663fb48198429086e16640324255861a0774126415782ae04b2126c30d150a390c0eb4245883a008211ccc3106f2359211bcc471c7a2ec211ac5e309d108ce86c818a845f07741c8401380261b7a116c013141508a6009873e8287004c0a1409d8026027209bc013026d) (q (ReplayFast.packedGroup 6 0xfc18480271e52388c33984231e0a1a2c7248129033e3bb416982930bc63bec6838f1b031e05a40ba826b03e23e4c11f42938012131c02d819902b607e444c8b3d05ea089c1c1816b040a2624149821111fd07de263805b1b3a2d9c7f086d304be1bbc79c8e0483db07e480780271a6a2d9c026867317ce2a2c0508f050d16108c198812904be067c7028a19031e09cc59e41af804e4912091c1f106d103ee76d900c80130c6c00481af01f6048c9028c188247048c5eb8f1b03b305d458041238246306460d8fbb01aa2fd2091c309183611a450f8fbb17ea17ec8f58c2081f700249028009035e003427a80fb03da054c00481af00560c6c18484bd160205d478d8b211e521b548be81230ce619ac3378007006a00dc7118d050d16392476b8433084e0bcc7d9812902c63fcc0ec8373039a32c41b58365051607da0f6c153173e2e846958b671e3643740268cbd0ce609c401a80370cb2074c1248e230d6e109c38f836f08c6121a07dc31b001206bc14b8315160205d479486731e0a07b41f980fb05661d7c6cd43159be21d7c6c94297863600240d781ed052e0fcc00481af06362c040ba8f29151619cc78280fb080e0cec1b5804c856739d472f8d2c81f700ac18485250bf60acc07d846919ca39d46968d75030a35a413585d90c9d0a5e6958889009907b60f682971be10b5681289ce852f05843c841ed82c22c020f5cb0102ea048e015812300a506be20081ae83d3031c1bc826c835f4374004416182ea00ac794812386ee3b7a020cfdf09d10026004831b061200fc02082fd0246323c3c8846902ea287c16083fb062a17c41a486ef0dda3904372816505ae0f3a091c04107f600245d8815308fa0c6c18484bd02b6311c2e4831d18ce1bd437883cb1f650106004831b061232340208123191e11a450f84070bf63252091c009191a2ec418d8153077a311a020c00917620c6c0208c8f0f22311c0ba814f07c101060048c8d17620c6c0a98c47160205d41f0400980820dd41fb82fd052e058418d803f0612131c75e86ed0dca002423482d5143d002675e86f11dae1bd478286ef1c821a1c33c83f705fa009c1848af315ee312c16d815b17d200048378007001200d401b80a30d6a048c0ba84b9025204b40b181850ab6091c7e3843c82470dd401f8ed31f5e43444d180e321d230ea020c40106360a5c8c3803f0612131c02d84bd02463eec7d98c9707123fc407e8b0101ee05f401886cb22620a3c79780db08de234c02083d723ca3f52091c161004e048c0a791c11881048e18d8297098e016c0b08027230e00fc184800d09ea0ca43c8852308d205d40be817f143e0b040d780f70eae010430083db07c60d3c7ea82271d62048c4af89eb095a27a40f381ed0826272c452845d0496023438e868301d1048e0f4813903d6048c0618fe518e227242738a32835f009c63481af06b63cda194d1c118d50a5e0b0831b061212f423e815302b60ee417e83f71dca3af400386ef0dea1bb437886791e0a19643728ed71fe60ce47d982971f020f3214bc47d02b612f41848fb305e602841e183cd02fa05fc14b833b082235bc1ec4297806212f41848fb305e60dd41e1803f0a4a0f7420e8221026a00848548c310652019c07581dd1d12017c14b84e887bb0c2415982d585aa0b021e9c349079d0f3618483c8867305841dc8ebd0dda1b9437a86591e0a009c19c837507ee0bf423e831b02b6054c01f84bd188209642928c711f020ba6292803f061212f476990d105d2038c08584df07a6272c1e2c61513e10ee620084bd06360c240b0815308fa056c1dc83c51f660f34580817507ba0f86791831c87bb0bcc00984c700b6461c4d5803f097a0c247d9847d006244c414783451e5e055c2c588d306760f5c1ecc58513dd0f360a9830918920c7437a86f107973c1432c8ed71f020f2601f8ed321a2033416089e508b217da1e3c03f061206744ec89d50a1243421e2cc4118d20ef68d78b00877310042e44297853e036c86f4161863605845da87910ebe05d45d58335005e0a5c837835b86b61b5a0b0c31b02c22ecc5808ba702ea05440c4869b1e0a390437a816505a641ea0b0c47d063600fc18483c305fa0fdc5d3815b02a231645d582f302c214945dd84110b0a27544f78d5b01223d644ef41619d7a1bd478286ef1c822e9c1fb87c513da1ad4868816122b90e7e28482c0872f1614912841115290c6e006839f00560ee46018d13029e2d9c339866b0cde1a2c734831b1af60a5c02686d5066202840198129033e00441888f9301b603440ba839686370e7c1dc800d0636131c02d92051b6a26ac86e84071b7a00c40ab828e87731a841cf43b3818e09b21d8cfb3244e0dcc29d439f801a31d41cf8c77080200345d68c43029e097418e80330dea3c141d6cf81212d0eae7ba8692874b3cd41d0439f801a2eb401382fd074a003425e82f3075631e42919227088e16cc1ba83f71d7a1bbc37f839f07410eae1ba83f705fa00345d68c43029e12f423e8ee5063a056c01986f50dda3c1432c86e50756149463f8f8105d30f0c1888e1521a2038c07a810b07a601744e585210c320ba21d5c311074f27b47c090d0874b41bc631439f866244c21cec1751e350e5e6a891ed19a10e5685d8050871f177c11f43778ce60d6e1698b5486b332142c28c8a8673) (ReplayFast.packedGroup 6 0x1043c881751f76002405c802b065a014c339866f1e0a39a4789809281c3183c20840938126347a05cc469061200fc0cc81f90561024e79b8d0280830024049804101c231945778aeb05ea09a2049c02b00a60024020802b01260b7405c82f50bc612f4339868b029a02b418a414da30e482a05cc0e1001201045a38b4b01260bd411381f907020b3486490a90e4e37ec0d283431431024e004804101260b740ad82f5044e0e041c19187017202b458940b982d62662049c009000600ac020889901c22fcc6c58cc702a6340c8fd86731e0a065c0ed8d908083056c00482dd00820384632809305e6089c01f8c81061202e42928c8b1ade0d6420189ef21a210441eb839e819327c430a89f2817302e41798227188a32145778baf15d60c2425e80c91356055c02e8d6f056503266428c3705e62bbc5748aed19022bac6418d2907ea01742118d1d0d0a1a2c34486871cae199c34e872117d200d401b80c9072e322a064c0010146082430783c902ea058c0c281f51c5502e61798227007e32146408aeb061212f410c838d06360b6c64185250a12322c16083f908220c1c1ac81b51d4e27ba049c0090006320401f8093186e03240a680ff0171053661b8003243206f205cc16b11fd024e00482f315de2bac18484bd05d602e202ec2f3069a13a2020c15b00120b740208c11181a024c5e080c717aa00fc184814d0a4a3c6c60b81751da62c0408680ff00ba303a0a6c25f1e35024e004804117aa0534608405d87f2242a020c1950056056c00482dd052e024c68f81ad0382010429281c91a3e0bcc11383091e523c6c339866f02ea196476b8df70791010668f82f306123ca43398f0503da010478d81751da63fec07a805c83db347c7c08b008383002466c8d1f097a000c8fd86731e0a065c0f68dda835b002468f814d86120e7418d40b980620a3a049c0b9052e0654179822706e6056c00482dd0612024c0a681ad0a4a3c6c13881751da62c0407180f5021a03fc02e81c107661cec671899313e613841e241c199b6378c063890b0c3624520d6c14d05e600fc18481c9038201040d6873b1e3627b40ba90d0808312f42ec804083933bbc58041c199b606b60638292829b00ac029866f1dae19cc34582f3044e0dcc65780c7029a149419d81ad1a420fe47de8331025a108c89841ad8a4a0cec179822706e600fc1848b010a12100c16080011f7a0f5c6b788a0829b031c01580530ce239443378ed70ce61a2c17984bd029a34840e0833b1eca16cc0d684e8838312f42ec8314829b031c0dc918705e612f44d584e90b661224000409385e6089c01f83090012000c065814d03823c6c13881751da63e4c049890311fe083c270891283830bcc25e816b09da108c62e414d8012000c01580530ce23944657814d0a4a0cec2de8346829b002465781b9000600ac02986711ca212f40e08d21059e053419d41c1a30e0bcc25e89ab039102e60ca82f304320a5c015815b00a6087433980b91c92070416d431b807e3eba0e0c03f06123ebc07680d302ea14241608ead03810ba60ba8fae85b712f4184918705e60bac11384e90bbe17647d69225056711bc39a421d85e600fc1848faf02fe087214bc19505e6002416e8dd51a463ca433986710d16394414b82b31bba33c458042b3801233740638d23007e00ac0ad82dd061212f416d82e9062a149472f8de902ea0fe415943159e2e13a2174c5b30bb23d946f442db801233740ad82dd097a000c16781ed1bd10a5e0048d23007e0b741848cf11f5d065600480e11b0e03840048d8b05ba065414b42b39f2643444854297998e340c0fb8bf28527397412fc90f04b305d47c941f783d2038c1ce8ed283db14940a6c14d037b07cc0b58e731311065600480e11a0600fc6c58309073a3eba070c00903da06f48078009032a348c5b3866f1cd23b5c339868b1e0a0b740178b750002038419880a10a4a04a40c78de9033e09cc50c8002832b00240ca81ed975e17346424195832a06f60048c5718210656004900f1abe3752070c2f5097a261450181948013003407081bd175a00245b386d30dde07e47f48c04837b0024263805b033206f40708009174e2ed40f68e3317562acc263805b241507b607081bd00122ed45d381511c662eac5d481f917662acc17a84c700b6089c1c183811fc2097c5dd827307fe3c920dec009098e016c0cc800901c207e417a822707060e049029187098e016c6118c5716262fda070c009098e016c0cc81ed001a06f40048c790b9a318c57382f5098e016c07041ed8012131c02d81990012461c263805b05ea089c1c18381162600240de81ed03ee461c17a822707060e0416d829302b60dcc01f82fd097a310414b8c71139a0ffc37a86ed1e0a1964372818904b205d417442978a4a0b344ec4293898e016c5898c6a83ef07b417e81bd00120b6c62c8c4b05fa009c4cf842304be32844e68e0b0dde1bd437883310d0e3c1476b8129031e00040cf82730142286462d41ed837a002417a84c700b6461c11381f907060e046248c971c662c4c63441bd8012131c02d8199247207b400481f705ea131c02d800d044e07e41c1838116de06f46be41f783da00240068f290cde39a419181f91b7d07b691c81ec832b0bd40ca41ed8012461c263805b033207e417a822707060e0400e81ed03ee))) (q (q (ReplayFast.packedGroup 6 0x11440ad843113e9055e0728d9c8183055c0ca8c490182019468a803f0d9a40ac69c4157846208640ca823102ae03946348da317ee3ca436986ef0ce6392401280651afa00fc185840f21ea3bb40478da11e7a11a42d982c1228a332411983bb21223e4c7a58b3c84670c941aa80f324250446178908f02220a047a281da846306540ab8065102231dc6e28c05004a3bb40a380228447044484e4203858611a418488f90575055e0ca81571be6080c10cc0e51b3d080e64c80651b821d7c101415782ae06540728c691b2618b45fb415784320654161875f21523ab41118c8d1766326c21291bd04ba20e453c86ed242a46b408b837302ae30e2111d02b044508ae1aa81b5037e03cc7f384e2844737d43168c26843306540328c771b6a18b460242039c0e0bfc87c41cd81ca31a20cac1951bbe46a46c44195832a378c0e68de11bbe12c46908c83181e3ca4012866f1e223b5c2d98b81029e397c0ba8b391b560b0c185803f033a11b4100ced321a203cc07a8218839b348464181950ebe36ac7638c0e83631c9472b8e36832b377c6908ddd190610c40a8802b0d1904be0ed9207061640ea049c209152a024c118822b0446042c08d894514ae298c4bc88e7039a154c09741938c1e2a648e48ea9036227220b1d18716ed036681786050b52075a027c30b007e17cc17e83ff0dda0a4c28086e502ea116476983d5058100be01780d9009e10bc017800902c6326c624813d1765058e017800902c62cf40c9827300ca065401690930ce63c140c5817521e633b46e180c5007e0c2c23b8f931275064e68391db1a71058e027802f0012037c0c9819502c600b406f80530cde39a461385e3040643020cad1a31b41064e0278009005e341c69c80df02c70bfc01685e30406382a027c02f009e03666908c0f001204f46f0404f809e00bc004819302c6002464d8c8d080a47fc16280d882c700240178193032a058c6954195801200bc8e181939b42341c8d08192809f00bc0278d8919b6374c641802d0012378464180c71f3234820c9d0cd2072364a027c02f0012013c6468c3923fe31a464d840506f203661438ca4809f00bc004804f01b2058e01680530ce61b4c78287370dde058c17f84b702f608cc18e4163a2da37d206ccda11b2633248a980c70dde1b4c0b1404f809e0bfc01784b71a0e0a1c0168d2b204e32ca027c02f001234e2017c02f04d2013a036c17b048d013e11c8c45047200bc1308d0300da013c0c98002809f344417a85f30c1e00242f180df009e0dcc1be83bf195e44a406c8265051d013e68883050be635943838195009d01b6100830b007e0bd400485e301be0a5c657838501b23ebc036919b241a05141604297860a0df415842618472311411c8d1f005e0a5c68141aba2e60df466c41939a2210bc25b8caf03260df40d5420186160bd41438305096e424c33586b322ea0dcc65781d701b21304100826106350ac625b82871d721baa14bcfd9212908e630780090472182c8e48ea9222203d476984f3058e29fc540861f14d108e601783ff0be62a6411c83ff007e0c2c8688175063a0a4e185803f07fe0c142f986f50dda140439b86e508b22e6c16082d707a50a3e1a58a9084d312dc0bd8f9f0e65097e0328bd284730b1c541418580ca3402017c00904d200bc6c782391912000c1398009182a0ff40a78fa31e5236c4339803f06163c140c2817506363e4c86884771272338211cc02f04d208e40048c891b1e305406f85e305ea053c711842309d245045e74239805e00246c78dd9182a00246af8c88805f09a4004802f05fa0ffc8168c5f04e63c9c5dc402f85fa0ffc004902d18de00bc12f82fd07fe40b4017823885171b4c84942698012349c1ff80091a1a313c17e8ee0848f12dc1238e3684bf0bd42f180df22d24524198842323ed080e1018331179d091e39c84fe830722340c14211924628341088a148127024c12386230c362a9a123c09314e2185c5364227804a00b45f9422594d229fc30c8a82843b37dc20880928363182c30281b10a6a163200fc14f003d02e62be80b88213160408440c9898a032210ccaa116e5080e17a898483eb02b426a41ed8012411a0edc2c3067d07262008fe4838305540f441ad9a220ffc68a419998ee0ffc639419787f6341a0cac3fd080e34820c1ca2d1169058e5fb8f0918d1055e07680ba829b245c00140eb913624a4499820f125503461018a9f13dd033e4a389591292255a064c3892369011e02380028173159c7424047a3e2011c640409395322a5430c8a6a808303244e5400d84e63c92004c00d001201045b2809303320024020809301720c440068c0118e634446d4814f0a46009c25e8e23084603440678d79244e0ec42ec84031b6503460638ccf1f520da416f8224819f00346398c011abe36a205cc041001200346d48c7300063004688809302d6033c6bc80271e5219cc345814f0252067c3378e691dae19ac7138be9009a2dd400380a1066203ac00880d1199d024e0048041001a31cc0068dad1802009c029866f1cd20c8c6bc82f302a6060a020c0411f7600240498c6515d22bb45d7830908d21e440ba803f01720b046228c810692053c79b83350dae1b3c36c91551e0a3924334843b085605940b182d70976053c5f481850002001c01a803703a6091c14587288127) (ReplayFast.packedGroup 6 0x6bc07282270033103c0888018844f2f440cb893c835f02fc060804d05fa45840d78bd6835702fc0268201018202fc02681aa8433313c41c8d628403019462140c3940e345a05fc04d00e20cec06080bf0186051c68f40c397aa030c018820121d63442100c37504023112061c0c318890806012828906021c2205fcc450cae340a038c04d067603040728071017e0fec20782008357019491c8bd2817f01c46818c4517aa02fc68888110187348c16e903c817f1c5c6224071817e06ac0388c4718820fdc1ba806518861d7c0b980c3189d01c603880be835702fc17e805f00e2311c6208c4b06ea16fc1fb8319055e1bbc3788d4d0dfe3b5c1d08031066238345d380a11fe501c617e805f00e2487c5eb40bf988a017c68f837507ea07f2038c37507ee07f2026c0c1017e03940268d8d05fa31b46c6921f17f5013611380c105fa039402680bf043201c412385db081e0a0432780df035501c606f838501da3f342f781f100e22ffc63884b300ca36147948ed30ce605d483b4071881e424403891e68433089c06082fd01ca02fc10c824797fe487c6384219809a103c11382190181089e05f804d01ca36442078bf318ca3ca43398e49085e091c06f8226848f123c8394231842e04a2113c5db050207de32781ab82de386412041a180f647720c6c30105b1013605f80c1009a03946cb8d8d05fa43ea024c15509624854118804882930c248dd404d8292013405f80c101ca06340328c62831b0bf4032818d1af50526072814882af0cc44d84149809a02fc0608d8718ca35e40ab8b6681871f8c6b1404d81ca013406080bf0186319c75e86ef06ea0fdc17e8fed03ee217a061c0c1009a02fc17e81a1035e2fd2026c0bf0182030c0268149239e2eba0a4c04d044e393c029404d98ca361c5f9822700a60dd4185803f029e19cc335866f0ce21a2c3748e5107ea056400180db009a363c2588e5f224e05d4868885e809b053c01f830b08fa11a41608349009a0284094819f135a467400840c382b6114407281ab1b1502fe0a480c3018202fc0328c7b2472301a0a4c149102209820c6c3f72059052613080bf0186091c06082fd06321bbc37a86ed0da63c14372814904ca2fb416182fd21ee088c5cb8bb6829302fc06080c3048e098417e8149205a32420a4c2c321520d2410482fd06321bc476b86ed0dca1bd47828375044642e41e781750aea095c8168af9176e009c0a7800102920632132cc911e523072130c03f0616091c05f80c301820bf418c86f51e0a056c1d3814f02a230a2123c0bf07f60302118c00520f9076e0aa913a83430bf41fb83751d7a3b7c37780051fd9030e05f80c1018601940d08bbb18fe009c0a78fe904621bbc6508687039f10c409641a18182073c05f40c3817e03040329205018606845578ab3175a0fec7f482c30dea1bb439b824703b62ec2123c6e500ca2eb416182fd0ebe0674111906d17710686032824715ca2b841fd8fe9004e053c37786f50de23c9437f86871e0a3b5c0c48be90002092401a80370142028c09681290d5a108c21b819f0d4600c477d9167034231d41378c34848f030c118c2c307f63fa437a8a791e0a04347b44223a152405476940c382b6030c4ec82cb061600fc17e83170dea3c141fd83a684330fec100c171146507de7208ef3021a3cfa0e7c2fd062e1bbc2858eed000a073a061c14f04a902fe05f8c13017e03046f680c31bae07dc6d78c87029e44b47bc8b3883ef2044609814f190e056c5bf834101ba337c848800302e6031447f40c3990e030c6d787171825030e6438c131e5219cc345814f06ea00ac1fa803103ee379416190a91c4604a4211819f0552080419880c31f7907de79486730d16053c015804d014204a40cf916703ee337a059c213016505260a4804884033ab48e8808680330a0400c85db01be07848ee40bf817e0b740ad826083fb032c72981588033103c2ed8018835710c48464157896609e20a6c23b029902fe05f80c102ae322c5d7814f0356204464041ab85860dd41fa81ab0eca32220d5caeb09620c2c854819d007e0d2422c846d03561c9434c84cd031216cc0ba820083570c1437286e707a246648764157817e03040ab88111e5219c4728866b0dca19cc39b868b07de009416190a9033a1d7c1a48ead08b206ac6ec837507ea053c0ac80310006036c09681290846067c8e882a8835700fc1858305096246dc87684fb0b6605d42f88ed3063611dc86880e30356193c6fb83d082af02fc16180c1182e2b245638157181a076e17881db0445055e5b3866b0dca19cc39b83f5058642a40ce875f0692116460a90ed060a05d48c790b8817f03040ab80bf19161c5c6d940bf817e0bc45b18efb0682037420784a3093e3f0470b814f063d02fe0988b6518e62da46d480bf004a3ca40a783750ce619ac33786710d163b5c72881590006036c62e821906623d8c1d080c70992333c72f81fd02ea3cbc7d488d70e3244e43594219829e00940cac04d010702840414157975e30045b3866b032a30340ab8efa832b12cc89a415796ce19cc2119196818306540ab8d37018234d45038c4882af091c10c82470182055c0a88230848f03040ad8195048e0544130c16f1331091e64b8c231e5200743698e230dde108c8de8efb1be108e620e8220846701945038c768463)) (q (ReplayFast.packedGroup 6 0x34f4060858502a6183c4e189fc84070bc436682bb0586003c2c082a51caa080a11cd02b1a35089e06f906a843b01945f841f7975640ac5fe41b380ca301a0d2c1a51e5906be1fd8c18809f013c7f441a59c52471a08ccefb01ba110422487270231064e1fd8c9682c33b5471041438a3e388a078d2351bf102f607880bc82330bc41a08efb099e0efa089c3fb1c0103ee1fd8c9881770fec6f9409587f61092037c06f17a2025412f84f500e200245ee840113a102560378bdf17a22e9c04a8bdd01762ef41bc80c7058902ee032813f17a502560378bd1174e2f7c17f8abb072606e40328bd3061602545ec840101762ef41bc80c71aaa1b0a05dc06517a60c2c55d81b9059d02560328bd3174e2f7c17f83f7027e0ae45de406f80de019404a8c43004a0e546564095a04a469c2008065127a310a037c06f1882009405d80091a16100404a829705fa017c6838be5072a32aa05dc06f1a1a0bfc04ac401061600fc0378c4120f61bbc369900d195605847d7406f80de025401f909702fa03dc07e875f00120c2c8c381b9204a1b2c05d80db01f60d440748fd5048e06740d18a010a12144c008840d1aee089419d40fb91a60b04834850f0a260fac1f8840d02420b7c1c4833b1ade09347978aa501d715946ff40bb81763b8a074c03f212e461c1a88fd502fa03f4365830b01b6091c0d18a01012600441eb84c3053638c205dc6ff0da6017c6a68f09189a09dc6184095806202540ce8239215102e6185803f1da63e4c079810501d502560378009061600fc8c38393037202e40bf817d0d9602ec8de86ef012a036c07480671d5a3f5412388d3012503a601880210062036c040829b083d02ee8de86ef0da6390479481af189902e60378009061600fc8c381b906363b4c7c9847701e604140758ca911a63bdc05d80938346004414d833d068a3cbc39681dd044d01fe627804f189101be037923501260b0c0ce846d08ce1164854830b007e461c0dc803101f6082490883c3212e03dc1a8834f02ea034c12380b906762ca48de86ef0dea03a437f87370226050c03f83a102320cc4154848d0449050e19d85b91212031c65a411385a20b5c1bc84fd196d03ee91a80930586067422c803f1a9a02ec84b817501d246f205cc40d04fa0a640548f2f0172256c0ee40e98dde1bd436987371e12313c83c8c4c81a700c423382c30a5a122c2068299054e3cbc2fc895a81773b8c04acd4d00be1b4c37f8f09189230c462683f704dd024e1619187037203b43e6408d9fce0c2c01f9187030206cc0a2814280df025405d809301a600fc84b84c70a56461c0dc806f067616e47a092170ddd01fe54b82571302047412588f5011a074c07486c904e901be06d8031081a0a0450080a7014a03ec2ea85cb13c24434328807f00de05bc11d40fb8502103406d81f681a7131c295805f0b7e10048de80d304f61bb42068c4f1862217c8d64093898e14ac1c980c10c1e10142dc80d30c1e03ec888841103262a5c88b821d1cee298c2ce809281f7183c185803f1da611dc86880f5152e182c88b821c81a70e4c6a685eb152e045c4aa40bb812a4094076830b007e3ebc263852b0726030430784050b7203ec2f580d31fce02ec83385371d3503ee3078411152d025609f8095189a350407d8cb4812b02540d2803f06160bcc11b9097230e0e4c0dc82af0d86044c225833105da0dcc88682fb0b66176459483a485f7036c274852f219e103411f807b140106966a6809506160bcc8c3839303720abc361811308960cc4176837302d613c42d983a90e0639447aa86f31e1246ca067c98719a902560678393061600fc18381b90062036c185803f230e3b4c23b90d101e6041407a82b31dee03ac160809500d606947d982fb0a6a173c2d485910c9a098410e833a834b13045998207034a0e3a075c0311d5a1afc1aa40cf9a9a0e4c0dc805f05e60c2c01f918700620c247698f9308ee43440ff82b31dee03ac7d980cd0582025417d853503ba16a42c8864d019e0cea075c2f3098212fc0758f2f1ff237fa184c30b007e0c1e7f383071f6634a483391fd05810c1e01884bf21e20b0475682ef9fde00820a1c2c11d5a050a09fc30b007e04fc7d740bb861600fc1608ead06aa0e3405d413f86d204d409f919a85d70cec16dc52701810b660328c0885730ae418c42b78e6e1bd486342b380622b440d981b505e60adc15940558da62c244e7805485730ae437742cf8716044a162c40105fe358c0028edc852716b414940eb922e136407542b780623ab4132835485670b0423a841b05dd044e17982370d86044c79742b1993a252c67742af867a0cba005cfad00150a6601882c305520a94197829912b503ee07d903e852f07f41688ede852716bc0eb40198c1e149c00c428f89a2133421182d71eb60aa2083c2f1020d09ee78782d703f9086610c8e0a84f30fec6d042658042151c09242618a6200242974257952e0484537424784fe09ec0e342198662478a0d5c2b70a2d044675688928033013400c839a8183006402680c11a4a0fec62682fd127a2f7205fc3fb218501c65ef875f17b5006605f80c100e2013419d81ab02220fec0728c410032311c1ba8218844f16bc11f4219844e0b0c3af8218844f312c80c8ba6835f00fc1858ef51f5d04460d580c1017e0bf4038804d0676) (ReplayFast.packedGroup 6 0x461c76980b921a2041477b82c10282017400881e106b903ee00480cf1602034e0ba801f001a01bc8718bb502a24692041c0cf01a606b4006806f02d6056c004803f0616020c0ba8ed321a2042c06acfcf1435034e0678009160205d4041c01f001a01bc0418c1f1cea48b2067d23500fd007e006806f05fe2ee400f8e5e810700340378317234a1bbc17386d321ee095203fc009001a07da016c07f010600fc06986cd01aa003403780cf061605bc0a7815b01e209840a3840f13262fb4006806f02b6053c08980fb004a3ca41388673005a1a2c118410982aa0f1a070c0c101c227b2041c07f007e034c36680d5001a01bc067830b02de053c0ad8083063a264c37a830d21a1034e06a800d00de034c07ec52b01e305bc0a780e982b62662069c0cf242201fa067c0d500fe00fc06786cd001a01bc5808175061605bc0a7815b131a034c160803f0d9a053c07e805b204a03a45f682b11cba06f461e40d38a122662067c00d00de2c0406a816f01a6033c295814f1331034e06a816f01ee01fc8c382c3033a0b0c02d80d3144d035606a807f00b6042409780090616461c07882392306487c64940f1801a01bc0788135a30e0c2c11c412f8212035403f805b001a01bc0ad814f0726002401f830b025e0cf402e84570582238405c405d868a0cf4004803117060a7c01f813500b904be018803f0616461c8988443025e0b0475682ef017104be898803105e6107470880211f2643440358fe103ba0e6202ec2f30616461c59981d7001200fc159812f072234a42c882c103ba16a402e90690a5e434423b864c825f0c2405c410981aa01fc02d9207058642a41928009230e0c2c11540f185fe487c647815524590356006806f160205d4004807f00b603540ca810919263c6c0784109801a01bc5808175017702ec8de40d58012461c097824a8187487c72e81d9219901fe01f800d00de016c03f8c6d16ce053c33986d31e0a1bbc7f483ad1b3d01fe006806f001201fc09e90cd18de09e449e407f8012461c03f800d00de2c040ba80bb237a40fc6cc40bb9e2a1bd2041c4010175017e1be8320805b05cc0a78e5f04b223fa006c0e50012003401682d9005a019400691db175900b60048029001a2ee40168ad5098e016c14a807f01aa309a016c0090052003460f8bb9005a017c8b28c2680bf00a40068009183e2ee48128bcb018e0422014d1a3018500360c2800d02c6054c02f800923fe00a406f8e0b01060c5a0c2c16322b60032041c3310dde1bc43438ed7010500360a981950012317c0b1805f029e267c2118435193e05ac4dc8ca7080e0032041c14f010600020b1c19502a600a4004833682a706140a98065005200248798f2902c635642f1915b01be1c641e0416382a600240cb805f15160cc40328009005243cc0b1818505ea054c18785e106fe41ac2058dd116d6075c08a827303ea136450e418580be054c8d18065001245b46dd415380be3ca436986ef0cde3b5c545833117ce108c0ca918702a6131c02d8009052a01fc8b7831d05fa101c1b581850e02072c7014195a346017a0a9c05f02a600a47948a8b0ce60cc434580db029e06520a9c1c9035e131c06a8b3d1d82054a0e4cb01204a05d400481af198a3c24335866f1cd207248f68f3719d1072679b8d6c835f00a487941ad880206ba0a2c0c5139d04265dc802d0392307a061c20100be2e9c02f800917be0bfc8b7806e80ff06a40848b8c80bf01bc072805f00ca030c037807f18860024032825f01ba051419d81ad1dc10516014840f0bae3a1c1dd407f80be002403f8d39189e097c061806f0052051491f833a80ff002402f825f018601bc014814506764614377828b00fd051620785d70431017e061805f00dd04261bf82f5061e075c25f823700122c041a782671666181c66a81811ee205142b0810904a214a4256405fa2b6017c1bf82f500123c0406e90250662353c860833b1cd21bc48c28c4f196e031476140c3840201bc061800904be00a411d913d0499097e17f82fd1a71093606a8d2a81870804004806f0052030c11dc23b188d030e1008065001201bc1268d131a622c040ba80c2849b0804004806f005241bc17f90251d7e031c65b423ba036313a100c0e500dd065e38c916e830b0bfc17e8e0882a737d40048df2818712dc038ceff212501be0378ba717a201945e980c309ea00240388aab17b9030e0378bdf05fe438c5d3406f8186054c620806f1a0a3ca436986ef1e723fa419d84151a0d054e0618d0d05fe310401281851e523b7c33981971c923f1458040c38476054c12680090402019468c80c302a6002411d824d040201945b386d30dde097c8d38319035a0baa12fc153047608045b386d30dde3ce420a833a84030804126c009049a31347948f6b0da647a469b424d849a095e79486d30dde19cc1f78efb08464102126c75f2032312a0a9c23b02a6019462190f51a3508e691b8b6282a73dac408815b230e0c2c11c81b900622d8c77d815301ba135a125c03f06162c041bf905d21e20b041a79187203e112c5998f710bba456c29782e28473019412582391885092e408824b049a10c4800424d940e313a125cd3f2056312a123cb0105860674236818104ce06a211dc06f188e0194689823b0ebe34b40048a071a5d08ee0378d3105fe487c62341538a56)))) (q (q (ReplayFast.packedGroup 6 0xc643778e41003e000402a806186223bd418d405d8a16012200fc05d0002018417f82fd2302309c580840102ea307c123801e8107031c16a4061805201741f9804900ca00040168c09061605b41fd8401184e307c07b8f49020e236405e86771795017686e804880b740b4024c049000201945d640498002012402d8bb305fa02fc016405b809200b4580817503a1013e710802c8093000402482c31769012600080490ebe2ed2024c19d08b20004006806f00922ee48ff87ac8093067422c8001005a2ed45dc8b01048e05d45d8907908020ada000c00d00de019402d805d0002318c6bf8155243e397436a82fd02ea00cc84b8d7c800300b4006806f00923ca43378ed70cd6389c33983ef004a0174185804f02aa09c490f80b71cba3ddc00081d305a20b4c17e8f0702ea09240038035006e132c3108ed316020c6c21680e3169e2d4c664826d016a1adc841821b0eb61712027c00d00923ca436986ef00ba016c0278fe91b39013e027830b005a003403780491e521b4c37786731e0a009402e805b1602094403085090a1e144c6ca8eed063a27fc78383f31b4e16cc7af404f801a01bc024805d00b606540618da48093017402d800d18d601bc0aa802d06160124027806118d20bf418b86f11dae46940ba831b18660df40ed81ba80c3017402d8b0104a2144c0d4404f80ba016c006802d098e14ac6378061009e31a2030c05d00b60184016404980ba016c0068c6b00de0554633804918d20bf475e83f70dda1b948d28175059a088a024c05d001a319c0248c6f00de016c6358155005a2c0412881750a120624259869b1daa0afc78e8e7f18a631c42d989bc8093017402d800d18d600b42638049039a0186580825102ea11648ea404986ea0034037802d05fa0c5c3788ed700921bb202ec05d001a01bc016808f02aa020c90f8e5d0daa0be417e81750066018407b82328107017402d82cb00ca020c5b18c7481070174041808f80b60034032802d18f2009479486d31dda43cc37782fd1e0e37240478f39237a36fc2d98dcb0d8236da02ec00d00de02ec0aa802d00ba00b4263800d00de024c02d816f02b602ec0aa80f104c2103c4c98095061600fc7698f9301e6041404d889f06ca264204ac0930616016c006806f005a131c580837f20ba033428280f0812702ec0168a07017603f404a800d00de02ec0aa805b02b603ec07e802d098e038405680bb001a01bc0aa831d0de23b5c00080a10dea3c14016805b02b604248c3830b007e131c792826b031205d47698f9321a2035405c81731952234c0498ef681fb00340378155005a2c040ba91a503120b4c0b0869a817700b405d825700b602ec016800d00de131c0ad814f01f603c40b78261082a103c0c9899281f7016c006806f005a033626380fc817702ec006806f1e5219bc76b866b1c4e009477682fd0616016c0a78e5f11aa05d40038ed316020c6c0718df1210633aa05dc05b191e016c5798af7061600fc006806f02b6053c013800d00de46f420086ef0dea1bc479286871e0a3b5c0c48be9000205d41248035006e028c7c990d1025a04a432a890b042e196a04dc2f106aa033404d4083801a01bc01691bd0dde1a1c0aa8027039d013e02780c080bf0aec2a5820280b700b4006806f0106019402f80bb00b61d7c63b82fd098e03ec0cc83190dde1a1c0858027029e1cc2085c02d098e019402f80830176016c3af80fb18ee31d475e86ef1daa0cca07dc2db18fd02ee02f806501f631f401684b100ca017c05d8c7500ca017c5718ae7010631dc02d802d1fd21bbc76a811881770034037802d00be019404180bb18ed03ee02d8811001a01bc016805f0106016c16184c702de067423690a9230e0c2c01f854b01f63b4c23b90d101e63bdc1aa85430c1a042c2c48651092a025406ac0d51409042e2968df7146502ee1fd8fe906ea097490a86ec8107020c02d82c300be2c043af819d02ea1164123800d00de00b48ea80bb192503ee01684c702de060465c800d00de053c4c640838106017c006806f00ca04f463e40838106017c006806f00ca00b402d8ae715c60bc472a8027029e1a4434681750846425c00782aa8107017c0328c75005a019402f91bd0dde390476a80f709663bcc78e817501a631fa02fc05f005a009402986d30dde020c263831d080e030407d85270e1a0c5a07dc0650559017e006805f00dd034e29382c8819f1aac1f44083832a020c02d875f1e521b4c377921f063a0bf420088111be9020e006806f0eaa2c0202dc00d00de0194016819500b6318c6c1802500be131c6be8019138a361202fcf290cde3b5c78c8175029e009477e909680b700fc1858195001a01bc01684c7029e016c6378149069201747698b010636038c0e680191866017c638405d82ea1a4202dc00d00de00b47948f190ce605d47828b011e9a3ca436986ef098e0c5c18e82fd219a3cf400c86211b4500b6016805b0366019402e407f89ba27e202ec00900b600b40148c0880b7016c006806f00ca00b463d814f1b02050c032802d00b631ec3168db880b70024006806f00ca00b40ca8c7d21c63c6465e8afb0e3100b6006806f005a016c02e8bb717f600fc5b386d30dde468c61686cd18523c6c0ba8b011fd2309202ec07f026a03ec04180cf00fe00240698009007e0c2c09f82b301b6) (q (ReplayFast.packedGroup 6 0x2bf40bd82890fa60234047404b84a63e6a01bc035006200dc0e781931e52053c3378ed716720254185804b018603b45f2812703f601c2025c193029e080c794866f1dae2ce404a86711ca219cc72480c72402012c77a8b0080970c2c01f804d1cb614ac0c88175017100de06d8753032e12c479482390ce60cec1f78e49050205bc8a581f114e6090201ac0e5020e03940a1819521a63ca43378ed70cd61b9401284b11e2216e40a78e5f167205d409a8b01007e0c2c18d812d009a4344066830507ea3f6c1118ffd0f79001e00381cb0052076401a8e370d263b5c67d8be9004600e491a806e806b076413381ca800f009c025820901fa064c5b3866f1cd23cdc083814f1dae2ce404a866b1c4e19cc3458025039a085c91a80310402392c38081a5000e00dc01a80a1014604a40cf912522ce1a8c06186ad018e07a41278f888097009c0ea80490372012c0188057016a2f947d4806901c20b941b980ef096e06340308071811a0c6a02bc04b01b600ac1bc80c7096e015c3398f551c92040c0b2806102ea00fc185923516024344115815b01c20fd4485404b805601240ca8f370dae392409180491e6e48f436c4027804e000c02581d303b205e401481b12371012e0728003009600c403880fd032603ec1018f290196053c2df86730cde19c41f78f050d163b5c728812b1672080404a82c3051d01c6072804b00e205b40c2805509623ca40a78e251cbe19bc0b181751dae2ce403282c3160202e4854407180e2421c0d74071804a01c46e7819680e3032c7cd404b825e041c84390d2804f000c02580fd032603ec0ec814f21ee19bc76b8b39012a19c4728866b1c4e19cc34580cb1d7e041c0138031246a08043808e4b0142001c094819f22ce030c1bc80b306c5012e038817904d6000c0ed81cb003e00a40378027029e012c01682f300fe111c898833d02d638dc0bd843f1cae06f434c818680ff0bcc037802302b60b2c6a3845b131a435c03f404b80723cdc19a8dcd0d9e1b640a986db0cd240948bc804b0392011c1b285fc84d705e40e58267246a00a467d802284cf00a401683ab1c6d06960a780271fed01c60018071034a061402a8065029e38dc3478b38834b43dc33981a51c9238dc091d14b024602d2038c4b70006099c0c2817b19f601c40b19235025d099e185803f096e43dc33981a51c9238dc0b282e90169097e06e8efb16c63e44165830b09ad097600490d284b316e402d42578c1e0b6a12ac4390862044a128c0c70b72100c7c3424d89663c42125c4b3241d092606d9074848f28944578367145106ae1f181aa845f08bc0eb409786a6025c6734087810e465488d415785c213142618f2f0555018e0318156847712cc7878002831b0a240c6423980562db200cc009003108ce1808ff48163031405841c3881e14a41484005800a070a118cd710db9053645c88ad041e22aa000c0010299011e00080468457000416e421d8002123a10dc001231508660008f6e842f00045ca421580022b1a101c0011bd508060008de683ef000456441f580022c3a0f5c001171d07760008b7c8007000400141db80022baa0ecc0011911074e0008c8683a300045cc41cf80022e4a0e6c0011721072e0008bae8393000461b41bd8002322a0ddc001173906ce0008de4835f000460941ad800236ba0ccc0011bd9065e0008d24832b000468141938002349a0c2c0011a3d06060008b1c82f30004640416d8002375a0b4c00116f5058e0008dd482c300046ed41538002320a0a8c0011bc5051e0008c0e828700045f9414180022d1209fc001169104d60008d78825f00046c3412d8002362208cc0011b21044e0008d8a821700045a3410980022d2a083c0011b1d03f60008c1481f700046ec40f1800237ba070c0011a4103560008cdc819b000466340c38002338205fc001161902f60008ce2817700045e040b78002333a05ac001195d02b60008c10813700046ee4095800236c2049c0011b55023e0008c00810700046d6406f800231ca032c0011b5101860008d1080bb00045b4405b800236ca02ac0011819013e0008c16809300045ea402d80023192014c0011889008e0008c84803f0004577400d8b3a140a000c00d0002007c10e800d0002007c0118bf707f6003400f800100462fdc17e902d1755008e006801f000200a4011802d160210540ba862717fd00a6006801f000207da011c00d0002007c5fa8401003e00340008bf500462fdc8b08baa8047007c006800117ea00b40148bfd0966007c000800d00462fe418e8357009d008e016800d003e0004234831d0dde3b547208f1d02ca05d470d8bfe803f0004016800d00de131c032801f00aa016c5618ac5004645fc0248c0305e23954113404988020004024805500b601748bf405b80aa0bf4169801f00920004016805b0106017c03040839ed6016a030ce251845016e02a82d3003e0124000802d0ebe016c7128c1a80b7100402a82fd003e0124000802d0106306418e86ef00b639040308252810707ac024405d8106016e799804880ab007c032800100aa016c1fd8401080e301460184151815015602a805d072600340378049005a0c5c3778e411daa12cc584808e80ab015400f8049000200b40d68093080e19dc6108f2b1785024e2008054811f3bcc0b48e7f02f2085202ac02d0092) (ReplayFast.packedGroup 6 0x425c06b800d06fe1d9c17881e2801b014c06b8009212e05f48c8830f204a00c405881df00fa0034010811d0242045c0088d6102de018c01b8003008e17ac0a6892506da247a031c58100ad0086006807d01ae00c40ef80f700a6425c0be919115fe1b2c57f8031001205f4187816f00c6008415582df07d201ac04c86cd01d501ae0428d610305008601881df053a34cc077806b0041018e15282a905be256c69983e90a26008404e832b1231003603e80d701ee014c0049097001a0a6c0b7806312b647145134063822e048406b800d053601f40298009068a17941879025016205bc12080471239003603e80530012035c1a285e5067a0cc401881df061e4094058804d001a0fcc08e8121022e022c797846b00c6082c15380e30a2e05bc04882411366000c02381bd033208647df408b803e07d40ee80250155018e06b829f067a0d1403e80310012110407f816f0b16091a006c0d7067a0d1403e803103be014c84b817d01ee464457f86cb1e5e003414f8d5701fe162c468400d861e035c01881df067a0d1407b8aff08d6075c0298f2f00fa002415380e702de035c3af803103be014c07b8aff1e5e0cf41a2846b01c6108400d9191212e05f4365807d001217941879025016200348c4809f1faa09240018063095a440c06440638272351484d400d81ae00c40ef805301ee2bfc79780e3067a0d142359191212e05f4365807d00121794187902501620f0c1f180630a2e022c0da80910202082406d8103021a00341b788951156189445c400d947225940068a12821b285c4b386251479040e492892106de222a080c003050a069c84d40e780620a9c1308d470356234a071c46f08ca0b2a03ec0d70062077c812805301ee002484b817d23220c3c3a5840d0bf60b7c1c38aff07d61b2c8428171008e039c0778f2f01fe0a9c03e847901c6192a03ec0d7006203dc2068aff03be014c0049191212e05f4365908502e2000c187902501621d5c0ad822b131223fc4ce8213041e045403e8a0881ff0a7c20c8417013a2462077cdff1aae03ae0ad822b131e264c1b5889e81cf39c407585ec81c70bb424b81ab05950326064811503ce090c14240c9a13608f4001405380a60e243008f8b022e04743a185450a7a150c06b853507be002484b817d23220a8c01880370bd639cc0644053871218047c58121023a0fcc07b85450a7a150c06b853507be013418783f100261d0c26285410012425c0ba833105420a6c15180e304c2162c28b924106a23f5403981ef0296014c11281bc80a7098401280530ce619c47828e5101ce2a940c485b3049a065a073c161205202f2039c0730489038e0be875f0d56049404e40d78012039484b8175014a00b2069c60f04c2266202dc05b037a3b1c19d40d182f232f40c240cb84b206b2061d09316d619bc1768e6901ce13a203fc1f300fd02ce1878236816344341318206808303442a48040815f0d04026405da30e0172053c269009d0286033802c80ff12cc5f0872e80cf01fc052403980fe00e409681950286009479486731c92028408c8f2b014e019c10e825d0502092c79040a78a4e397408940a1832a050c12e8f290ce63c141f7807f007204b40128101000612cc1268f1d0b66428c097407f807204b40ca8143004a05d4580813500fe3ca47d2867302260fbc0bd84b3020e03dc06981191e3a093409785bb000600e4096807f0286009412590a280ff01fc0ca403980720292033d05f02ce041c259825c80730f0c0ca8143004a05d40bd810706220974794824d0ce619ac7248e270072000c2dd81190032044c7d28135007e0c6c03380cc807306540bd810704ba050c794866b0db6009412685b302ea00e4050912d026902861888195028600fc769831b014e052407180cd025e07040894039832a0f0c0a1802506920284083825d1e5212cc126867307de132c052817502ee00e408c801904a900e62aa81950286041c12e8f290cde3b5c33586db0ce60fbc2d984b3004a04fc0a08f1d0b7616d40978003014e04d414480391ee60c044c182b506f6104c85f40a79da604348cf40a582863c640ca40a1832a1d4c0a1408d860a0f0c16082bd08b204ec27d85f3018101c6038811880ff09740bd810680e3098401740679aea3dfc0584063813209947a8405780ae018c1b0835f116d018e4588367145d015e4598a3106da28aa026c04b009a01560728142809b072c02a804d000e015c01f86cd015a051c1fa837500ce00240d7803101da02ec12980e3021a03fc08281fd015e3ef449080630005019e76981751e36012202bc009035e051c1ba808f05120c0425989830e4a015c78e804e80af051c1ba83f5001206bc04783010512260c37e81cb02b2000c7f687070466038c39284b30062095c71782cb084641246a3825305be035a026c00700aa013402b85fb03ee085407b840d0e8642141f58387014e02948538fd51601015e0e58009047606ba026c1cb001206bc2598055009e100c2dc8f1d204a1cac73680ba8097002400340378102004403390a0806b037417a830f01ee0dfc0d48cd31e06353c73e81b705ea096a003c00702f201540c28f290ce6392407d817b0435001e00381cb005204f40ec4027806200b2003c007004e00d40188037009203f410a804b01da2f947d4812703f6051c1b9830502de))) (q (q (ReplayFast.packedGroup 6 0x10c092822080430054002803b010640640d6401b868a0cf414d846b003e08bc11f4017804600140108015809600460088029002a0654072800d01ba005c8a08fc8802f06540728261005e0cea00ac0111df6108c014822b1c45004600a822b0021005601d806f001a10bc0498005016e0df41658b63026a0a1c07280090e322cdc04a4011800a056c0088031059a42a44c680dd002a008c0448112802b0374483842f001a00c40248015004e028403880cd00f242dc20780c5210a000a00ac43513ae13744ec40118022108c77d82cd04aa005401e401182b6066c0d2869d00220b344eb8451002b00240068b828023056c01d805d1df60d045bf801504be037469d801111fe42440c78205006a000a00ac03b00ba05bc905816a800342645b1803101ba0034165809716c63bec24f84490882131c1a082f10062037439383bf1cde3b6400b85d102e6021c00a801b00ae01dc08f800080930a3401ec0e521a500ee01d8029001a054c0988004801703b4005403b800a2d9c335866f0db63b5c9148005001a44b40704039826e057200ec15b003a0dac1b289dc803b001400e83f51ce900d61068988806703740e14021a032074a00bc3af0b4a355c155401387ea0dd401290b2800b013400b8033081e001407e831101ca050c178821503ee00846ff803101ba08b4009811d19cd00ce00b81af09660084026801701ca050c17881af001a051c019808f05120c0406e903680670084026801701ca050c178800501fa003402f803f23c637fc0188fdd0222234a002c033001a051c1828017035e12c402680e502860bc410a81f70042478c6ff80dd1cde168c21190370702355c1158004806700340a3830509ea013400b80e502860bc40d78021081e14b402785f3006602ec1be8dff08463ba4144887f011e0c2c06c4033809a005c0728b7f0285008600b80af00a9007e1498206802f005c004804d03ee085407e800d028e012400f80df1376029a00fc01f02860124004821503ee013400b8003004226ec027827301fa00340a3804f0be6072c182804d085e02ec0a2837d1e5a0ff4339866b0df61b9431483cf06be3b0a010c0dd0099005e00b804d03ee0854001920b001203f40068147060a02b40268143050e10bc05d915106fa12d200bc04d085e007c0a180ad002e072a00fc04d042a07dc12f4017828a3ed2007c5d701850036006800f0726001a009cd5702de0042007c01f002e0034187802100260dfc2058b8d20ba0bc42d38607037e453c007803f1ea21aac15282ab076e089c1658447112d00860068021000e007c2f8800d171a07640e5802d069200cc0378303005245e401d86e08067007c00b800d007e453c072860705ea02ca010c01f0afa008400b800d01ee0c3c019803f1da6453c0ba86070a8614d42a0800703ca03940524033801a00cc0038049001a0dfc2058b8d0692064c0308195007a0392019c00d006601340a1803501c900ce006801f0be200e4019403d85ea08c48bc4039803e17c4006803901ca04d408383031e5219cc01dc737046900e60068034806703ec032830300d9007e006801e8043005c00681b70a8a181c00fc1a9000d005e00b8003061e0034003840d01ee3d240b588d9003e046c08a82830c6618dc0c18f0d0421007e187800d000e0dfc87e80f7002e000c2068f4911b205ac00f802100f603745004021801a001c7b880e51ed6028200fc0012136043c03a83b50305005e07b800d000e037c2ed82812122456c0d08ec480270034003401184c208ac074400d8026003401082f305be1d0c8128011003e076c0158016801b0b7c006803b007e003c00a80f70e8203e408e81170d56020200fc0210026004402682df0e86003401f805b05e605bc6a59025007600f4019800f002a071c36582490006011c2f580d10b7a100c4938117146d004e187801303ae00246a58011009a0084006800f003e074c0ed802902ae108c385401f801a00fc008800900261d0c02690250066009402d8cbd032e061412880b4802f02fc5c5816904a20742009c2ed00260084006803d007e005c007801f037206040288052803f0044026800900260084006803f002e003c01c81d3003e076c0288d470046108c0aa8b2a80a30e1c176806680730044026838705da004c010800d007e005c0078051007207740b480651f4a019c0b14051870e0bb481280bf016e07d47d2806701a900e6008804d004a003401980510cde3b5c8588009070e0bb40098021001a005c007803903d62e2c03381b280730044026802500a219c4728838705da004c010800d002e003c07b803900b2018c035806724020742035d2010375019e6ab82ab054e3cbc071842080c7103480840598042003401e803f00a7351c749805903d900e6006803b007e3d42010c011001a00ec01e803f00420dcc1c58009009a0394066825d032a042c0848135025e00b47948fa5018e00e43388113066239441d183a907e616cc2dc811904fa149c0544021804200240728039005900863a180090022003401d803f01ee0c3c01080e502321aac163815f04ba04bc1f88a110b72180c54082f704510086006803b007e03dc18780ce8023003401d803f03f22e340728011005a1aac0334011971a102c0fc837f001a00ec01f80f705e23d443558539044e1d441db400d81ee) (ReplayFast.packedGroup 4 0x42dc3aa8ed280170374001800d007e0c2c0058191001e03cc7f38ed2801f0bd47c78355217a0c4a005c00310220034005802f0012001c17a801103a2076c207800e8023002400380dd085e0a1c002800d000600ec02e89bb02a203c40de80bd060a0df459b400b800648d4006802f0012042c08c8033000d000e002800d002a0394008803b000e000c0ca8135025e044c09680a1059a05541fa90a9078e04cc7c740038022001c18884f5002a001401d805d006200840cd80230006082406d801302fe05f43658037068a0a6c14f8017003e03b4034800b22ce092401c846f045605bc0f0821f113e262c4cb89951336034c4ae80a3008a1b1c826401780760174010803103360044003801302fa05fc365800301b600dc19e802305360d14396846b0622003400a8369045e0c9c2d481c5050209fc1308df708220574060822b0081004e00180db004600c4010819b007e00440038311001a00ec02e80b906363b4c23b8ca901ea041477b80370346006a001c031004200fc008800706220054006800302e6004c05c831b1da6434423b8f930582011c08281ff122e222c49080730039004e0018015000a004400b81750f92011c0098e5d030a065c03f80b48027001400681630366026c2df8012804700c40108011000e00340ce90a92192)) (q (ReplayFast.packedGroup 2 0x6b2004c00b00760394004809500de0754030400b807e000c0068005001600240a4875f003203941a4803d032a04b408c83fd005a02840158f29066242dc339866f1da63c14374817503160dc430f824c8017001c002800d007e0c2c00188110016039401e8195025a041c01680a109623ca43398737011a) (ReplayFast.packedGroup 1 0x2c01d806f000a009400680030002001c032804b04ae06b4065824c8003002c01d8009026a000c02e8f910002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26450 : (runProg 6 (evenMask 217) (s26450,get4 s26450 0) p26450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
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
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h36 h38 h44 h56 h71 h72 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u70 := (R u80 (R u72 (R u71 Z381 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z384 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z387 71) 72) 80)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s26450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4444,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1495 u85 85),Z5416,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2446 44),(R (R Z6848 u68 68) u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3251,Z7843,Z3251,Z3251⟩⟩,⟨⟨(R u74 Z507 74),(R Z4720 u56 56),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u80 Z1648 80),(R (R Z5784 u36 36) u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2651,(R (R Z7010 u70 70) u104 104),Z2651,Z2651⟩,Z3463⟩,⟨⟨(R u80 Z806 80),Z5075,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1969 37),(R Z6094 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2831 u56 56),(R Z7643 u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3746⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z5308 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R Z6610 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7738,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4128⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4528,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1528,(R Z5462 u22 22),Z1528,Z1528⟩,⟨Z2537,(R Z6873 u68 68),Z2537,Z2537⟩,Z3280⟩,⟨⟨Z565,Z4939,Z565,Z565⟩,⟨Z1756,(R Z5863 u56 56),Z1756,Z1756⟩,⟨Z2688,(R Z7033 u70 70),Z2688,Z2688⟩,Z3550⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5095 u22 22),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u57 Z2076 57),(R Z6471 u88 88),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2858,(R (R Z7662 u88 88) u104 104),Z2858,Z2858⟩,Z3794⟩,⟨⟨(R Z1330 u10 10),Z5327,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2350 u38 38),Z6655,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3136 121),Z7761,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4588 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1550,(R Z5508 u22 22),Z1550,Z1550⟩,⟨Z2570,(R (R Z6972 u70 70) u88 88),Z2570,Z2570⟩,Z3305⟩,⟨⟨(R Z670 u69 69),Z4985,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1817,(R Z5992 u68 68),Z1817,Z1817⟩,⟨(R u101 Z2734 101),Z7349,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3613⟩,⟨⟨(R u91 Z977 91),Z5172,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2161 74),Z6526,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2939 121),(R Z7685 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3841⟩,⟨⟨(R u91 Z1389 91),Z5360,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,(R (R Z6771 u68 68) u104 104),Z2381,Z2381⟩,⟨Z3179,Z7788,Z3179,Z3179⟩,Z4292⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4660 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1590 91),Z5688,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2618,(R Z6991 u70 70),Z2618,Z2618⟩,Z3351⟩,⟨⟨(R u74 Z716 74),Z5033,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u101 Z1892 101),(R Z6065 u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2794,(R Z7375 u104 104),Z2794,Z2794⟩,Z3649⟩,⟨⟨(R u21 Z1057 21),Z5205,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2227 44),Z6566,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),(R Z7708 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3882⟩,⟨⟨(R u91 Z1424 91),Z5387,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R Z6828 u68 68) u88 88),Z2418,Z2418⟩,⟨Z3203,(R Z7810 u104 104),Z3203,Z3203⟩,(R Z4352 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4468,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1500,(R Z5432 u22 22),Z1500,Z1500⟩,⟨Z2464,(R Z6854 u68 68),Z2464,Z2464⟩,⟨Z3260,Z7848,Z3260,Z3260⟩⟩,⟨⟨(R u74 Z511 74),Z4905,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5798 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7014 u70 70) u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3491⟩,⟨⟨(R u80 Z810 80),Z5079,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1996 101),Z6254,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,(R Z7648 u88 88),Z2839,Z2839⟩,Z3754⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5315 u22 22),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2316 101),(R Z6617 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3096,(R Z7743 u104 104),Z3096,Z3096⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4544,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1538,(R (R Z5470 u22 22) u36 36),Z1538,Z1538⟩,⟨(R u18 Z2548 18),(R Z6878 u68 68),(R u18 Z2548 18),(R u18 Z2548 18)⟩,(R Z3289 u56 56)⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨Z1762,(R Z5871 u56 56),Z1762,Z1762⟩,⟨Z2692,(R Z7332 u88 88),Z2692,Z2692⟩,Z3569⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5115,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u121 Z2102 121),(R Z6490 u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2896,(R (R Z7666 u88 88) u104 104),Z2896,Z2896⟩,Z3813⟩,⟨⟨(R u27 Z1363 27),Z5337,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2354 u38 38),(R (R Z6720 u68 68) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7770 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4252⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4608 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1558 27),Z5567,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2581,(R (R Z6977 u70 70) u88 88),Z2581,Z2581⟩,Z3310⟩,⟨⟨Z681,Z4996,Z681,Z681⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6000 u68 68) u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2758,Z7357,Z2758,Z2758⟩,Z3618⟩,⟨⟨Z985,Z5176,Z985,Z985⟩,⟨Z2170,(R Z6539 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z7693,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3860⟩,⟨⟨Z1394,Z5364,Z1394,Z1394⟩,⟨Z2392,(R Z6776 u68 68),Z2392,Z2392⟩,⟨Z3186,Z7792,Z3186,Z3186⟩,Z4303⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4676,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1598 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,(R Z6996 u70 70),Z2626,Z2626⟩,Z3359⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5039,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u101 Z1898 101),(R (R Z6069 u70 70) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,Z7386,Z2800,Z2800⟩,Z3665⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5235,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u44 Z2235 44),(R Z6572 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z7719,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4052⟩,⟨⟨(R u91 Z1428 91),Z5397,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,(R Z6834 u68 68),Z2430,Z2430⟩,⟨Z3207,(R Z7814 u104 104),Z3207,Z3207⟩,(R Z4364 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4499 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1506,(R Z5443 u22 22),Z1506,Z1506⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6859 u68 68) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3265⟩,⟨⟨(R u27 Z522 27),Z4916,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5834 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2678,(R Z7024 u70 70),Z2678,Z2678⟩,Z3519⟩,⟨⟨(R u80 Z815 80),Z5085,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6450 u88 88),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2847,(R (R Z7652 u88 88) u104 104),Z2847,Z2847⟩,Z3780⟩,⟨⟨Z1254,(R Z5319 u22 22),Z1254,Z1254⟩,⟨Z2325,(R Z6621 u104 104),Z2325,Z2325⟩,⟨(R Z3102 u108 108),(R Z7747 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4560 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1542,(R Z5485 u22 22),Z1542,Z1542⟩,⟨(R u18 Z2554 18),(R (R Z6920 u70 70) u88 88),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3295⟩,⟨⟨(R Z642 u5 5),(R Z4957 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1787 u36 36),(R (R Z5955 u68 68) u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),(R Z7337 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩,⟨⟨(R u27 Z941 27),Z5122,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2117,(R Z6501 u104 104),Z2117,Z2117⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7676 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3818⟩,⟨⟨(R u91 Z1379 91),Z5341,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R (R Z6725 u68 68) u70 70),Z2368,Z2368⟩,⟨Z3155,(R Z7774 u104 104),Z3155,Z3155⟩,Z4268⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4632,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1566 27),(R Z5588 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2590 u82 82),(R (R Z6981 u70 70) u88 88),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3315⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z5013 u36 36),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u37 Z1879 37),(R Z6018 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7364,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3633⟩,⟨⟨(R u18 Z1002 18),Z5185,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z2214,Z6550,Z2214,Z2214⟩,⟨(R u57 Z2948 57),Z7699,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3868⟩,⟨⟨(R u27 Z1399 27),Z5372,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,(R (R Z6819 u68 68) u88 88),Z2404,Z2404⟩,⟨Z3194,Z7796,Z3194,Z3194⟩,Z4312⟩⟩,⟨⟨⟨(R u74 Z489 74),Z4692,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1617,(R Z5749 u56 56),Z1617,Z1617⟩,⟨Z2639,(R Z7000 u70 70),Z2639,Z2639⟩,Z3376⟩,⟨⟨(R u80 Z754 80),Z5048,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1936 101),(R Z6078 u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,Z7395,Z2804,Z2804⟩,Z3691⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5245,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6586,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2998,Z7726,Z2998,Z2998⟩,Z4080⟩,⟨⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2434,(R Z6839 u68 68),Z2434,Z2434⟩,⟨Z3211,Z7833,Z3211,Z3211⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1513,(R Z5452 u22 22),Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R Z6869 u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩,⟨⟨(R u91 Z554 91),Z4931,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5849 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2684,(R Z7028 u70 70),Z2684,Z2684⟩,Z3545⟩,⟨⟨(R u80 Z819 80),(R Z5090 u22 22),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6458 u88 88),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2854,(R Z7657 u88 88),Z2854,Z2854⟩,Z3787⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5323 u22 22) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,(R Z6626 u104 104),Z2341,Z2341⟩,⟨(R u57 Z3111 57),Z7757,(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4575 u36 36) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1546,(R Z5493 u22 22),Z1546,Z1546⟩,⟨(R u18 Z2560 18),(R Z6927 u70 70),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3301⟩,⟨⟨(R Z665 u69 69),(R Z4964 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1811,(R (R Z5982 u68 68) u88 88),Z1811,Z1811⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7342 u88 88),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3589⟩,⟨⟨(R u91 Z967 91),Z5141,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2148,Z6510,Z2148,Z2148⟩,⟨(R u121 Z2933 121),(R Z7680 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3825⟩,⟨⟨(R u91 Z1384 91),Z5350,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,(R (R Z6729 u68 68) u70 70),Z2377,Z2377⟩,⟨Z3172,Z7784,Z3172,Z3172⟩,Z4280⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z4648,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u91 Z1580 91),Z5644,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R Z6987 u70 70),Z2594,Z2594⟩,Z3326⟩,⟨⟨(R u74 Z704 74),Z5021,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6054 u70 70) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2788,(R Z7371 u104 104),Z2788,Z2788⟩,Z3641⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z5191,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R Z2221 u108 108),Z6556,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7703,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3877⟩,⟨⟨(R u27 Z1404 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2411,(R (R Z6824 u68 68) u88 88),Z2411,Z2411⟩,⟨Z3199,(R Z7806 u104 104),Z3199,Z3199⟩,(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u74 Z500 74),Z4708,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1629 u16 16),(R (R Z5770 u36 36) u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2645,(R Z7005 u70 70),Z2645,Z2645⟩,Z3443⟩,⟨⟨(R u80 Z760 80),Z5061,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1958,(R Z6089 u70 70),Z1958,Z1958⟩,⟨Z2824,(R Z7637 u88 88),Z2824,Z2824⟩,Z3697⟩,⟨⟨(R u21 Z1150 21),(R Z5294 u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z2285 37),Z6598,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4104⟩,⟨⟨Z1470,(R Z5408 u56 56),Z1470,Z1470⟩,⟨Z2438,(R Z6844 u68 68),Z2438,Z2438⟩,⟨Z3240,Z7838,Z3240,Z3240⟩,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4456 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨(R u44 Z2447 44),(R Z6850 u68 68),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3257,Z7844,Z3257,Z3257⟩⟩,⟨⟨(R u74 Z508 74),Z4724,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u80 Z1651 80),(R (R Z5785 u36 36) u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,(R (R Z7011 u70 70) u104 104),Z2656,Z2656⟩,Z3465⟩,⟨⟨(R u80 Z807 80),Z5076,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u37 Z1970 37),(R Z6246 u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2834,(R (R Z7644 u88 88) u104 104),Z2834,Z2834⟩,Z3749⟩,⟨⟨Z1206,(R Z5309 u56 56),Z1206,Z1206⟩,⟨(R u101 Z2310 101),(R Z6611 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,Z7739,Z3052,Z3052⟩,Z4140⟩⟩,⟨⟨⟨Z35,Z4532,Z35,Z35⟩,⟨Z1530,(R Z5463 u22 22),Z1530,Z1530⟩,⟨Z2541,(R Z6874 u68 68),Z2541,Z2541⟩,Z3283⟩,⟨⟨(R u44 Z585 44),Z4940,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1759,Z5866,Z1759,Z1759⟩,⟨Z2689,(R Z7034 u70 70),Z2689,Z2689⟩,Z3563⟩,⟨⟨(R u80 Z826 80),(R (R Z5098 u22 22) u56 56),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z2086,(R Z6478 u88 88),Z2086,Z2086⟩,⟨Z2886,(R (R Z7663 u88 88) u104 104),Z2886,Z2886⟩,Z3799⟩,⟨⟨(R u74 Z1345 74),Z5333,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2351 u38 38),Z6674,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3137 121),Z7762,(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1551,Z5516,Z1551,Z1551⟩,⟨Z2573,(R (R Z6973 u70 70) u88 88),Z2573,Z2573⟩,Z3307⟩,⟨⟨Z671,Z4986,Z671,Z671⟩,⟨Z1847,(R Z5994 u68 68),Z1847,Z1847⟩,⟨(R u101 Z2738 101),Z7350,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3614⟩,⟨⟨(R u91 Z979 91),Z5173,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u74 Z2162 74),Z6534,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2940 121),(R Z7686 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3854⟩,⟨⟨(R u91 Z1390 91),Z5361,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R Z6773 u68 68),Z2382,Z2382⟩,⟨Z3180,Z7789,Z3180,Z3180⟩,Z4296⟩⟩,⟨⟨⟨Z406,Z4664,Z406,Z406⟩,⟨(R u91 Z1591 91),(R Z5689 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2620,(R Z6992 u70 70),Z2620,Z2620⟩,Z3352⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨(R u101 Z1894 101),(R Z6066 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2795,(R Z7376 u104 104),Z2795,Z2795⟩,Z3651⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5206,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u44 Z2229 44),(R Z6569 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),(R Z7709 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3886⟩,⟨⟨(R u91 Z1425 91),Z5388,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,(R Z6829 u68 68),Z2420,Z2420⟩,⟨Z3204,(R Z7811 u104 104),Z3204,Z3204⟩,(R (R Z4355 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1501,(R (R Z5433 u22 22) u36 36),Z1501,Z1501⟩,⟨(R u80 Z2465 80),(R Z6855 u68 68),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3262,Z7852,Z3262,Z3262⟩⟩,⟨⟨Z512,(R Z4906 u22 22),Z512,Z512⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5799,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2674,(R (R Z7015 u70 70) u104 104),Z2674,Z2674⟩,Z3495⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5081,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6256,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2840,(R Z7649 u88 88),Z2840,Z2840⟩,Z3756⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5316 u22 22),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2317 101),(R Z6618 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u108 108),(R Z7744 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z4160⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4548,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1539,(R Z5473 u22 22),Z1539,Z1539⟩,⟨(R u18 Z2551 18),(R Z6879 u68 68),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3291⟩,⟨⟨Z624,(R Z4954 u22 22),Z624,Z624⟩,⟨Z1763,(R Z5879 u70 70),Z1763,Z1763⟩,⟨Z2693,(R Z7333 u88 88),Z2693,Z2693⟩,Z3570⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z5116,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u121 Z2106 121),(R Z6492 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7673 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3814⟩,⟨⟨(R u27 Z1364 27),Z5338,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2356,(R (R Z6721 u68 68) u70 70),Z2356,Z2356⟩,⟨(R u121 Z3144 121),(R Z7771 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4612,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z1559 27),Z5572,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R (R Z6978 u70 70) u88 88),Z2584,Z2584⟩,Z3311⟩,⟨⟨Z691,Z4997,Z691,Z691⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6006 u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7358,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3619⟩,⟨⟨Z989,Z5177,Z989,Z989⟩,⟨(R u44 Z2175 44),(R Z6540 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),Z7694,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3861⟩,⟨⟨(R u27 Z1395 27),Z5366,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2395,(R Z6777 u68 68),Z2395,Z2395⟩,⟨Z3188,Z7793,Z3188,Z3188⟩,Z4304⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4680 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1606,(R Z5734 u56 56),Z1606,Z1606⟩,⟨Z2627,(R Z6997 u70 70),Z2627,Z2627⟩,Z3372⟩,⟨⟨(R u80 Z751 80),Z5042,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1899 101),(R (R Z6070 u70 70) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,Z7388,Z2801,Z2801⟩,Z3670⟩,⟨⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),Z5240,(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88)⟩,⟨(R u44 Z2236 44),Z6580,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2980 121),Z7720,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4060⟩,⟨⟨(R u91 Z1429 91),Z5398,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,(R Z6835 u68 68),Z2431,Z2431⟩,⟨Z3208,(R Z7815 u104 104),Z3208,Z3208⟩,(R Z4368 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4500 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1507,(R Z5447 u22 22),Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R (R Z6860 u68 68) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3267⟩,⟨⟨(R u27 Z524 27),Z4921,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5844,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2679,(R Z7025 u70 70),Z2679,Z2679⟩,Z3521⟩,⟨⟨(R u80 Z816 80),Z5086,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6452 u88 88),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2850,(R Z7654 u88 88),Z2850,Z2850⟩,Z3783⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5320 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R Z6622 u104 104),Z2329,Z2329⟩,⟨(R Z3103 u108 108),Z7754,(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R Z4176 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z4564 u36 36),Z88,Z88⟩,⟨Z1543,(R (R Z5490 u22 22) u56 56),Z1543,Z1543⟩,⟨(R u18 Z2556 18),(R Z6922 u70 70),(R u18 Z2556 18),(R u18 Z2556 18)⟩,Z3297⟩,⟨⟨(R Z643 u5 5),(R Z4958 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1788 u36 36),(R (R Z5956 u68 68) u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7338 u88 88),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3577⟩,⟨⟨(R u27 Z945 27),Z5125,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2119 44),(R Z6502 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2929 57),(R Z7677 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3820⟩,⟨⟨(R u91 Z1380 91),Z5345,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,(R (R Z6726 u68 68) u70 70),Z2371,Z2371⟩,⟨Z3158,(R Z7775 u104 104),Z3158,Z3158⟩,Z4271⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4636 u56 56),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2591 u82 82),(R Z6982 u70 70),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3316⟩,⟨⟨(R u80 Z700 80),(R Z5014 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u37 Z1880 37),(R Z6022 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2780,Z7365,Z2780,Z2780⟩,Z3635⟩,⟨⟨(R u18 Z1005 18),(R Z5187 u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R Z2217 u108 108),Z6551,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),Z7700,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3873⟩,⟨⟨(R u27 Z1400 27),(R Z5374 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R (R Z6820 u68 68) u88 88),Z2406,Z2406⟩,⟨Z3195,(R Z7803 u104 104),Z3195,Z3195⟩,(R Z4315 u22 22)⟩⟩,⟨⟨⟨(R u74 Z495 74),(R Z4696 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1621,(R (R Z5757 u36 36) u56 56),Z1621,Z1621⟩,⟨Z2641,(R (R Z7001 u70 70) u104 104),Z2641,Z2641⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5049,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u101 Z1937 101),(R Z6085 u70 70),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,(R Z7633 u88 88),Z2805,Z2805⟩,Z3692⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z5252,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z2276,Z6593,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7729,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4084 u36 36)⟩,⟨⟨(R u21 Z1455 21),Z5402,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2435,(R (R Z6840 u68 68) u104 104),Z2435,Z2435⟩,⟨Z3219,Z7834,Z3219,Z3219⟩,(R Z4408 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4516 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1516,(R Z5457 u22 22),Z1516,Z1516⟩,⟨(R u121 Z2525 121),(R Z6870 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),Z4932,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1749,(R Z5853 u56 56),Z1749,Z1749⟩,⟨Z2685,(R Z7029 u70 70),Z2685,Z2685⟩,Z3546⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5091 u22 22),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6462 u88 88) u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2855,(R Z7658 u88 88),Z2855,Z2855⟩,Z3789⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5324 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,(R Z6627 u104 104),Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7758,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4576 u36 36) u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1547,(R (R Z5495 u22 22) u56 56),Z1547,Z1547⟩,⟨(R u18 Z2561 18),(R Z6928 u70 70),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3302⟩,⟨⟨(R Z666 u69 69),Z4967,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1812,(R (R Z5984 u68 68) u88 88),Z1812,Z1812⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7343,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3593⟩,⟨⟨(R u91 Z970 91),(R Z5144 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2150 74),Z6512,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2934 121),(R Z7681 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3830⟩,⟨⟨(R u91 Z1385 91),Z5351,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,(R (R Z6730 u68 68) u70 70),Z2378,Z2378⟩,⟨Z3173,Z7785,Z3173,Z3173⟩,Z4284⟩⟩,⟨⟨⟨(R u72 (R u71 Z333 71) 72),Z4652,(R u72 (R u71 Z333 71) 72),(R u72 (R u71 Z333 71) 72)⟩,⟨(R u91 Z1584 91),(R Z5665 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,(R Z6988 u70 70),Z2600,Z2600⟩,Z3331⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z5022,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u101 Z1889 101),(R Z6058 u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,(R Z7372 u104 104),Z2790,Z2790⟩,Z3642⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u88 88),Z5192,(R (R (R Z1038 u68 68) u82 82) u88 88),(R (R (R Z1038 u68 68) u82 82) u88 88)⟩,⟨Z2222,Z6558,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7704,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3879⟩,⟨⟨(R u91 Z1421 91),(R Z5379 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R (R Z6825 u68 68) u88 88),Z2414,Z2414⟩,⟨Z3200,(R Z7807 u104 104),Z3200,Z3200⟩,(R (R Z4332 u22 22) u36 36)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z4712 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u80 Z1635 80),(R Z5771 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2646,(R Z7006 u70 70),Z2646,Z2646⟩,Z3451⟩,⟨⟨(R u71 Z765 71),Z5067,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u37 Z1959 37),(R Z6090 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2827 u56 56),(R Z7638 u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3727⟩,⟨⟨(R u21 Z1152 21),Z5300,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2287 37),(R Z6606 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7735,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4108 u56 56)⟩,⟨⟨Z1476,Z5409,Z1476,Z1476⟩,⟨(R u44 Z2440 44),(R Z6845 u68 68),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,Z7839,Z3245,Z3245⟩,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4460,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1498 u85 85),(R Z5424 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,(R Z6851 u68 68),Z2449,Z2449⟩,⟨Z3258,Z7845,Z3258,Z3258⟩⟩,⟨⟨(R u74 Z509 74),Z4728,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1654 u88 88),Z5789,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2662,(R (R Z7012 u70 70) u104 104),Z2662,Z2662⟩,Z3488⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5077,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1972 37),Z6250,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2836,(R Z7646 u88 88),Z2836,Z2836⟩,Z3750⟩,⟨⟨(R (R Z1222 u8 8) u22 22),(R Z5313 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2311 101),(R Z6612 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3069 44),Z7740,(R u44 Z3069 44),(R u44 Z3069 44)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1535,(R (R Z5465 u22 22) u36 36),Z1535,Z1535⟩,⟨Z2542,(R Z6875 u68 68),Z2542,Z2542⟩,(R Z3286 u56 56)⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4945,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1760,(R Z5869 u56 56),Z1760,Z1760⟩,⟨Z2690,(R Z7035 u70 70),Z2690,Z2690⟩,Z3564⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z5099 u22 22),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u121 Z2093 121),(R Z6482 u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2887,(R (R Z7664 u88 88) u104 104),Z2887,Z2887⟩,Z3810⟩,⟨⟨(R u74 Z1352 74),Z5334,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2352,Z6682,Z2352,Z2352⟩,⟨(R u121 Z3138 121),Z7764,(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4244⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4596,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1552,Z5525,Z1552,Z1552⟩,⟨Z2578,(R (R (R Z6974 u70 70) u88 88) u104 104),Z2578,Z2578⟩,Z3308⟩,⟨⟨Z679,Z4994,Z679,Z679⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5996 u68 68),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2740 101),Z7351,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3615⟩,⟨⟨(R u91 Z980 91),(R Z5174 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2163 74),(R Z6537 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2941 121),(R Z7689 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3858⟩,⟨⟨(R u91 Z1391 91),Z5362,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z6774 u68 68),Z2388,Z2388⟩,⟨Z3181,Z7790,Z3181,Z3181⟩,(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4668,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1592 91),Z5695,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R (R Z6993 u70 70) u104 104),Z2621,Z2621⟩,Z3353⟩,⟨⟨Z740,Z5037,Z740,Z740⟩,⟨(R u101 Z1895 101),(R Z6067 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,Z7384,Z2797,Z2797⟩,Z3661⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z5215 u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u44 Z2230 44),(R Z6570 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),(R Z7710 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3890⟩,⟨⟨(R u91 Z1426 91),Z5390,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R Z6830 u68 68),Z2421,Z2421⟩,⟨Z3205,(R Z7812 u104 104),Z3205,Z3205⟩,(R (R Z4356 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z4476 u36 36),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1503,(R (R Z5439 u22 22) u56 56),Z1503,Z1503⟩,⟨(R u80 Z2471 80),(R (R Z6857 u68 68) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3263⟩,⟨⟨(R u27 Z518 27),Z4909,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5819 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2675,(R Z7022 u70 70),Z2675,Z2675⟩,Z3496⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5082,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1998 101),(R Z6262 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R Z7650 u88 88),Z2841,Z2841⟩,Z3763⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z5317 u22 22) u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),(R Z6619 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3100,(R Z7745 u104 104),Z3100,Z3100⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4552,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1540,(R Z5474 u22 22),Z1540,Z1540⟩,⟨Z2552,(R Z6881 u68 68),Z2552,Z2552⟩,Z3292⟩,⟨⟨Z628,(R Z4955 u22 22),Z628,Z628⟩,⟨Z1765,(R (R Z5953 u68 68) u70 70),Z1765,Z1765⟩,⟨Z2695,(R Z7334 u88 88),Z2695,Z2695⟩,Z3572⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z5119,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u121 Z2109 121),Z6494,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7674 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3816⟩,⟨⟨(R u27 Z1377 27),Z5339,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,(R (R Z6722 u68 68) u70 70),Z2365,Z2365⟩,⟨(R u121 Z3149 121),(R Z7772 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4263⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4616,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1560 27),Z5578,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2588,(R (R Z6979 u70 70) u88 88),Z2588,Z2588⟩,Z3313⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4999,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z6014 u68 68),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7359,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3620⟩,⟨⟨Z995,Z5178,Z995,Z995⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,⟨(R u121 Z2945 121),Z7696,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3864⟩,⟨⟨(R u27 Z1397 27),Z5370,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,(R Z6778 u68 68),Z2401,Z2401⟩,⟨Z3192,Z7794,Z3192,Z3192⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4684,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1608,(R Z5747 u56 56),Z1608,Z1608⟩,⟨Z2630,(R Z6998 u70 70),Z2630,Z2630⟩,Z3373⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5044,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u101 Z1901 101),(R (R Z6071 u70 70) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,Z7390,Z2802,Z2802⟩,Z3689⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z5241,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R u44 Z2239 44),Z6582,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),Z7721,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4064 u22 22)⟩,⟨⟨(R u91 Z1430 91),(R Z5399 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2432,(R Z6836 u68 68),Z2432,Z2432⟩,⟨Z3209,(R Z7816 u104 104),Z3209,Z3209⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4504,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1510,(R (R Z5450 u22 22) u56 56),Z1510,Z1510⟩,⟨(R u57 Z2493 57),(R (R Z6861 u68 68) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3268⟩,⟨⟨(R u27 Z531 27),(R Z4922 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1712,(R Z5847 u56 56),Z1712,Z1712⟩,⟨Z2680,(R Z7026 u70 70),Z2680,Z2680⟩,Z3524⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5087,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6454 u88 88),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2852,(R Z7655 u88 88),Z2852,Z2852⟩,Z3784⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z5321 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2333,(R Z6623 u104 104),Z2333,Z2333⟩,⟨Z3105,Z7755,Z3105,Z3105⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4568 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1544,(R Z5491 u22 22),Z1544,Z1544⟩,⟨(R u18 Z2557 18),(R Z6923 u70 70),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3298⟩,⟨⟨(R Z644 u5 5),(R Z4959 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1791,(R Z5966 u68 68),Z1791,Z1791⟩,⟨(R u37 Z2714 37),(R Z7340 u88 88),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3578⟩,⟨⟨(R u27 Z954 27),Z5127,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2128 44),(R Z6503 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2931 121),(R Z7678 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3823⟩,⟨⟨(R u91 Z1381 91),Z5347,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,(R (R Z6727 u68 68) u70 70),Z2374,Z2374⟩,⟨Z3160,Z7782,Z3160,Z3160⟩,Z4272⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4640,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1571 27),Z5595,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u82 82),(R Z6983 u70 70),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3319⟩,⟨⟨(R u80 Z701 80),(R (R Z5017 u36 36) u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u37 Z1883 37),(R Z6024 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2781,Z7367,Z2781,Z2781⟩,Z3637⟩,⟨⟨Z1008,(R Z5188 u56 56),Z1008,Z1008⟩,⟨(R Z2219 u108 108),Z6552,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),Z7701,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3874⟩,⟨⟨(R u27 Z1401 27),(R Z5375 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2407,(R (R (R Z6821 u68 68) u88 88) u104 104),Z2407,Z2407⟩,⟨Z3197,(R Z7804 u104 104),Z3197,Z3197⟩,(R Z4316 u22 22)⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4700,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1627 u16 16),(R Z5761 u36 36),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2642,(R Z7003 u70 70),Z2642,Z2642⟩,Z3380⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R Z5052 u56 56),(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u101 Z1939 101),(R Z6086 u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R Z7634 u88 88),Z2806,Z2806⟩,Z3694⟩,⟨⟨Z1148,Z5292,Z1148,Z1148⟩,⟨(R u37 Z2278 37),Z6595,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7730,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4088⟩,⟨⟨(R u21 Z1461 21),(R Z5404 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u44 Z2436 44),(R Z6842 u68 68),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3233,Z7835,Z3233,Z3233⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1519,(R (R Z5460 u22 22) u56 56),Z1519,Z1519⟩,⟨(R u121 Z2529 121),(R Z6871 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3276⟩,⟨⟨(R u91 Z558 91),Z4935,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1750,Z5854,Z1750,Z1750⟩,⟨Z2686,(R Z7031 u70 70),Z2686,Z2686⟩,Z3547⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z5092 u22 22) u36 36),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6464 u88 88) u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2856,(R Z7659 u88 88),Z2856,Z2856⟩,Z3791⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5325 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,(R Z6628 u104 104),Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7759,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4580 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1548,(R Z5506 u22 22),Z1548,Z1548⟩,⟨Z2562,(R Z6929 u70 70),Z2562,Z2562⟩,Z3303⟩,⟨⟨(R Z668 u69 69),Z4979,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1813,(R Z5986 u68 68),Z1813,Z1813⟩,⟨(R u101 Z2729 101),(R Z7345 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3595⟩,⟨⟨(R u91 Z971 91),Z5146,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2152 74),Z6513,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2935 121),(R Z7682 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3833⟩,⟨⟨(R u91 Z1387 91),Z5352,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,(R (R Z6767 u68 68) u88 88),Z2379,Z2379⟩,⟨Z3174,Z7786,Z3174,Z3174⟩,Z4287⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z4656,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R u91 Z1585 91),(R Z5669 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2615,(R Z6989 u70 70),Z2615,Z2615⟩,Z3339⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5026,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u101 Z1890 101),(R Z6062 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2792,(R Z7373 u104 104),Z2792,Z2792⟩,Z3644⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5193 u22 22),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u44 Z2224 44),Z6562,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),(R Z7706 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3880⟩,⟨⟨(R u91 Z1422 91),Z5382,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,(R (R Z6826 u68 68) u88 88),Z2415,Z2415⟩,⟨Z3201,(R Z7808 u104 104),Z3201,Z3201⟩,(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z4716 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u80 Z1642 80),(R (R Z5779 u36 36) u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2647,(R Z7007 u70 70),Z2647,Z2647⟩,Z3456⟩,⟨⟨(R u71 Z770 71),Z5071,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u37 Z1960 37),(R Z6091 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2829 u56 56),(R Z7641 u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3742⟩,⟨⟨(R u71 Z1193 71),Z5304,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z2291 37),(R Z6608 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7736,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4112⟩,⟨⟨Z1483,(R Z5412 u56 56),Z1483,Z1483⟩,⟨(R u44 Z2441 44),(R Z6846 u68 68),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3246,Z7840,Z3246,Z3246⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4464,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1499 u85 85),(R Z5431 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2452 44),(R Z6853 u68 68),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3259,Z7846,Z3259,Z3259⟩⟩,⟨⟨(R u74 Z510 74),Z4732,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5793,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7013 u70 70) u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3489⟩,⟨⟨(R u80 Z809 80),(R Z5078 u36 36),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1995 101),Z6251,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2837,(R Z7647 u88 88),Z2837,Z2837⟩,Z3752⟩,⟨⟨(R (R Z1223 u22 22) u56 56),(R Z5314 u22 22),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u101 Z2313 101),(R Z6614 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,(R Z7742 u104 104),Z3074,Z3074⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4540 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1537,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1537,Z1537⟩,⟨(R u18 Z2545 18),(R Z6876 u68 68),(R u18 Z2545 18),(R u18 Z2545 18)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4947,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1761,(R Z5870 u56 56),Z1761,Z1761⟩,⟨Z2691,(R Z7036 u70 70),Z2691,Z2691⟩,Z3566⟩,⟨⟨(R u18 Z898 18),(R Z5100 u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u121 Z2096 121),(R Z6486 u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2890,(R (R Z7665 u88 88) u104 104),Z2890,Z2890⟩,Z3811⟩,⟨⟨(R Z1355 u82 82),Z5335,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2353 u38 38),(R (R (R Z6719 u68 68) u70 70) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3142 121),Z7765,(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4604,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1554 27),Z5529,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2579,(R (R Z6976 u70 70) u88 88),Z2579,Z2579⟩,Z3309⟩,⟨⟨Z680,Z4995,Z680,Z680⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z5998 u68 68) u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2753,(R Z7354 u104 104),Z2753,Z2753⟩,Z3616⟩,⟨⟨(R u91 Z982 91),Z5175,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2164 u108 108),(R Z6538 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2942 121),Z7691,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3859⟩,⟨⟨(R u91 Z1393 91),(R Z5363 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R Z6775 u68 68),Z2389,Z2389⟩,⟨Z3183,Z7791,Z3183,Z3183⟩,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4672,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1597 91),Z5699,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,(R Z6995 u70 70),Z2623,Z2623⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R Z5038 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1896 101),(R Z6068 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,Z7385,Z2799,Z2799⟩,Z3663⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5219 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2233 44),(R Z6571 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),(R Z7711 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3891⟩,⟨⟨(R u91 Z1427 91),Z5394,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,(R (R Z6831 u68 68) u104 104),Z2429,Z2429⟩,⟨Z3206,(R Z7813 u104 104),Z3206,Z3206⟩,(R Z4360 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1504,(R Z5441 u22 22),Z1504,Z1504⟩,⟨(R u80 Z2477 80),(R (R Z6858 u68 68) u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3264⟩,⟨⟨(R u27 Z520 27),Z4915,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5820,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2677,(R Z7023 u70 70),Z2677,Z2677⟩,Z3517⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5084 u56 56),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6264 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2845,(R Z7651 u88 88),Z2845,Z2845⟩,Z3775⟩,⟨⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5318 u22 22),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2322 101),(R Z6620 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),(R Z7746 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4168⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4556 u36 36),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1541,(R Z5478 u22 22),Z1541,Z1541⟩,⟨Z2553,(R Z6883 u68 68),Z2553,Z2553⟩,Z3293⟩,⟨⟨(R Z640 u5 5),(R (R Z4956 u22 22) u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1786 u36 36),(R (R Z5954 u68 68) u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R (R Z7335 u88 88) u104 104),Z2700,Z2700⟩,Z3574⟩,⟨⟨Z936,Z5120,Z936,Z936⟩,⟨Z2112,Z6496,Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7675 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3817⟩,⟨⟨(R u91 Z1378 91),Z5340,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R Z7773 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4264⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4624,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1565 27),Z5579,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2589 u82 82),(R (R Z6980 u70 70) u88 88),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3314⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5000,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u37 Z1878 37),(R Z6016 u68 68),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7362 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3632⟩,⟨⟨(R u18 Z1001 18),Z5184,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z2207,Z6549,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7697 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3866⟩,⟨⟨(R u27 Z1398 27),Z5371,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,(R (R Z6818 u68 68) u88 88),Z2403,Z2403⟩,⟨Z3193,Z7795,Z3193,Z3193⟩,Z4308⟩⟩,⟨⟨⟨(R u74 Z488 74),Z4688,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1615,(R Z5748 u56 56),Z1615,Z1615⟩,⟨Z2632,(R Z6999 u70 70),Z2632,Z2632⟩,Z3375⟩,⟨⟨(R u80 Z753 80),Z5045,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6072 u70 70) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2803,Z7392,Z2803,Z2803⟩,Z3690⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),Z5244,(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88)⟩,⟨(R u44 Z2242 44),Z6584,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),Z7725,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4076⟩,⟨⟨Z1446,Z5400,Z1446,Z1446⟩,⟨Z2433,(R Z6838 u68 68),Z2433,Z2433⟩,⟨Z3210,(R Z7817 u104 104),Z3210,Z3210⟩,(R Z4384 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1512,(R Z5451 u22 22),Z1512,Z1512⟩,⟨(R u121 Z2516 121),(R (R Z6862 u68 68) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3270⟩,⟨⟨(R u91 Z548 91),Z4924,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5848 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2681,(R Z7027 u70 70),Z2681,Z2681⟩,Z3525⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5089 u22 22),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6456 u88 88),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2853,(R Z7656 u88 88),Z2853,Z2853⟩,Z3786⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5322 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2339,(R Z6625 u104 104),Z2339,Z2339⟩,⟨(R u57 Z3106 57),Z7756,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4572 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1545,(R Z5492 u22 22),Z1545,Z1545⟩,⟨(R u18 Z2559 18),(R (R Z6924 u70 70) u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3299⟩,⟨⟨Z660,(R Z4963 u22 22),Z660,Z660⟩,⟨Z1799,(R Z5968 u68 68),Z1799,Z1799⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7341 u88 88),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3579⟩,⟨⟨(R u91 Z964 91),Z5136,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2131 44),(R Z6504 u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2932 121),(R Z7679 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3824⟩,⟨⟨(R u91 Z1383 91),Z5349,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R (R Z6728 u68 68) u70 70),Z2376,Z2376⟩,⟨Z3166,Z7783,Z3166,Z3166⟩,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4644,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1572 27),(R Z5634 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2593 u82 82),(R (R Z6984 u70 70) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3322⟩,⟨⟨(R u74 Z703 74),(R Z5018 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u37 Z1885 37),(R Z6026 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,Z7368,Z2784,Z2784⟩,Z3639⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u88 88),Z5190,(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R (R Z1036 u68 68) u82 82) u88 88)⟩,⟨(R Z2220 u108 108),Z6554,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),Z7702,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3875⟩,⟨⟨(R u27 Z1403 27),(R Z5376 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2409,(R (R Z6823 u68 68) u88 88),Z2409,Z2409⟩,⟨Z3198,(R Z7805 u104 104),Z3198,Z3198⟩,(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u74 Z499 74),Z4704,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1628,(R Z5765 u36 36),Z1628,Z1628⟩,⟨Z2644,(R Z7004 u70 70),Z2644,Z2644⟩,Z3441⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5060,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6087 u70 70),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2817,(R (R Z7635 u88 88) u104 104),Z2817,Z2817⟩,Z3696⟩,⟨⟨(R u21 Z1149 21),Z5293,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z2281 37),Z6596,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7732,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4096⟩,⟨⟨(R u21 Z1467 21),Z5406,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,(R Z6843 u68 68),Z2437,Z2437⟩,⟨Z3234,Z7836,Z3234,Z3234⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1527,(R Z5461 u22 22),Z1527,Z1527⟩,⟨(R u121 Z2532 121),(R Z6872 u68 68),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3277⟩,⟨⟨Z560,(R Z4937 u22 22),Z560,Z560⟩,⟨Z1752,(R Z5857 u56 56),Z1752,Z1752⟩,⟨Z2687,(R Z7032 u70 70),Z2687,Z2687⟩,Z3548⟩,⟨⟨(R u80 Z822 80),(R Z5093 u22 22),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u57 Z2067 57),(R Z6470 u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2857,(R (R Z7661 u88 88) u104 104),Z2857,Z2857⟩,Z3792⟩,⟨⟨Z1307,(R Z5326 u22 22),Z1307,Z1307⟩,⟨Z2348,Z6653,Z2348,Z2348⟩,⟨(R u121 Z3132 121),Z7760,(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4584 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1549,(R Z5507 u22 22),Z1549,Z1549⟩,⟨Z2568,(R (R Z6971 u70 70) u88 88),Z2568,Z2568⟩,Z3304⟩,⟨⟨(R Z669 u69 69),Z4983,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1814,(R Z5990 u68 68),Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z7347,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3596⟩,⟨⟨(R u91 Z973 91),Z5166,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2160,Z6515,Z2160,Z2160⟩,⟨(R u121 Z2938 121),(R Z7683 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3835⟩,⟨⟨(R u91 Z1388 91),Z5356,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,(R Z6769 u68 68),Z2380,Z2380⟩,⟨Z3178,Z7787,Z3178,Z3178⟩,Z4288⟩⟩,⟨⟨⟨(R u72 (R u71 Z335 71) 72),(R Z4659 u56 56),(R u72 (R u71 Z335 71) 72),(R u72 (R u71 Z335 71) 72)⟩,⟨(R u91 Z1586 91),Z5687,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,(R Z6990 u70 70),Z2616,Z2616⟩,Z3341⟩,⟨⟨(R u80 Z713 80),Z5029,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 Z1891 101),(R Z6064 u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2793,(R Z7374 u104 104),Z2793,Z2793⟩,Z3645⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u88 88),Z5201,(R (R (R Z1041 u68 68) u82 82) u88 88),(R (R (R Z1041 u68 68) u82 82) u88 88)⟩,⟨(R u44 Z2226 44),Z6564,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),(R Z7707 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3881⟩,⟨⟨(R u91 Z1423 91),Z5383,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2416,(R (R Z6827 u68 68) u88 88),Z2416,Z2416⟩,⟨Z3202,(R Z7809 u104 104),Z3202,Z3202⟩,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u74 Z506 74),(R Z4719 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u80 Z1644 80),(R (R Z5783 u36 36) u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2649,(R Z7008 u70 70),Z2649,Z2649⟩,Z3460⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5073 u22 22),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1961 37),(R Z6092 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2830 u56 56),(R Z7642 u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3743⟩,⟨⟨(R u71 Z1194 71),Z5305,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2304 101),(R Z6609 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7737,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4116⟩,⟨⟨(R Z1494 u85 85),Z5415,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2443,(R Z6847 u68 68),Z2443,Z2443⟩,⟨Z3247,Z7842,Z3247,Z3247⟩,(R Z4432 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26450 ok26450)
