import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s23554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304193193394216) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 13288529990) (lf 3154452519) (lf 3154452519)) (lf 876635) (lf 991351)) (node (node (lf 40134926082057) (lf 1026926277485690944) (lf 40134926082057) (lf 40134926082057)) (node (lf 1581225) (lf 129751499767816) (lf 1581225) (lf 1581225)) (lf 16443416725) (lf 3227913)) (node (node (lf 117108525703317) (lf 837764099160358940) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228358203) (lf 103363622961166) (lf 4228358203) (lf 4228358203)) (lf 13134604257418382180388) (lf 3408193)) (node (node (lf 86322065875085) (lf 882803942785318926) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047702584) (lf 936856480001851424) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1135037413930598572) (lf 3473785))) (node (node (node (lf 1335431) (lf 117660831809622) (lf 1335431) (lf 1335431)) (node (lf 1384615) (lf 5460866824533992112136) (lf 1384615) (lf 1384615)) (lf 14027432133) (lf 8255135803)) (node (node (lf 147336437276676) (lf 1035944475614822484) (lf 147336437276676) (lf 147336437276676)) (node (lf 93091568007182266614972436) (lf 7231817308207136849932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14430052505) (lf 3178773)) (node (node (lf 10671562903) (lf 9371909845535072895004) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977629) (lf 738671705165398036) (lf 35738221977629) (lf 35738221977629)) (lf 9003074083391570215076) (lf 3162443)) (node (node (lf 2080595983) (lf 16577101844) (lf 2080595983) (lf 2080595983)) (node (lf 1728707) (lf 8781532974780047196196) (lf 1728707) (lf 1728707)) (lf 140203773452463) (lf 878300893584719896))) (node (node (node (lf 4630814725) (lf 107214061568046) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 7231790284410349322248) (lf 11611185293) (lf 11611185293)) (lf 14027448519) (lf 16980598973)) (node (node (lf 1171597) (lf 125357412712548) (lf 1171597) (lf 1171597)) (node (lf 1564857) (lf 103363488743436) (lf 1564857) (lf 1564857)) (lf 14698569883) (lf 3277089)) (node (node (lf 84122774184073) (lf 837768494254080052) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557073053) (lf 107762072190996) (lf 106115557073053) (lf 106115557073053)) (lf 15503794345) (lf 3211615)) (node (node (lf 1335331) (lf 2023456) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8707755023276515573828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007699) (lf 783712106397941788))) (node (node (node (lf 1543626759) (lf 1144021519816441908) (lf 1543626759) (lf 1543626759)) (node (lf 61027123585039) (lf 7674584199774221926408) (lf 61027123585039) (lf 61027123585039)) (lf 5839151123) (lf 16980385985)) (node (node (lf 14161240211) (lf 139651063988344) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 7231790287708884205582) (lf 3825639465) (lf 3825639465)) (lf 6510223393) (lf 3359023)) (node (node (lf 6862900449933387776138) (lf 1112503466297262088) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 107762474844186) (lf 4228341791) (lf 4228341791)) (lf 15906726115) (lf 3285391)) (node (node (lf 99517145063587) (lf 16577429564) (lf 99517145063587) (lf 99517145063587)) (lf 110514274869385) (lf 8389599349) (lf 1135014318951071772)))) (node (node (node (node (lf 286727) (lf 1026913083346157608) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 13960110160) (lf 11342766215) (lf 11342766215)) (lf 1794253) (lf 2089207)) (node (node (lf 9740205152083657170950) (lf 107215269593152) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 483379) (lf 7231763265011608305676) (lf 483379) (lf 483379)) (lf 5839151175) (lf 3244301)) (node (node (lf 117110136348821) (lf 6862999529118679597084) (lf 117110136348821) (lf 117110136348821)) (node (lf 855787295844221082) (lf 7674737325460087685134) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307497681093) (lf 3547567)) (node (node (lf 86321998758028) (lf 9530433550) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575613) (lf 936857579513495584) (lf 12953575613) (lf 12953575613)) (lf 1957999) (lf 3219847))) (node (node (node (lf 1597603) (lf 126456924831846) (lf 1597603) (lf 1597603)) (node (lf 1384613) (lf 7674476113383164837896) (lf 1384613) (lf 1384613)) (lf 13758931085) (lf 16980598971)) (node (node (lf 11611119757) (lf 1144030866671910996) (lf 11611119757) (lf 11611119757)) (node (lf 103915996881045) (lf 846753699786391564) (lf 103915996881045) (lf 103915996881045)) (lf 15101141145) (lf 3293461)) (node (node (lf 14429708439) (lf 837764099294576670) (lf 14429708439) (lf 14429708439)) (node (lf 11658900734477227950108) (lf 1062930883167911956) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 13208400242012121219110) (lf 3342667)) (node (node (lf 87421510402190) (lf 891811142845382682) (lf 87421510402190) (lf 87421510402190)) (node (lf 11953868501719538221060) (lf 8781587017975575740452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1144045712696787118) (lf 954870333587488792))) (node (node (node (lf 13221568645) (lf 878304193998700596) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 7674539163777948139528) (lf 15906218125) (lf 15906218125)) (lf 16040714383) (lf 139104664527037)) (node (node (lf 1712269) (lf 1135032463510175844) (lf 1712269) (lf 1712269)) (node (lf 1564851) (lf 107761535320076) (lf 1564851) (lf 1564851)) (lf 8523620443) (lf 3227941)) (node (node (lf 12416393365) (lf 1112466082901360648) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971869) (lf 108861583835156) (lf 139100905971869) (lf 139100905971869)) (lf 126459139653800) (lf 3342691)) (node (node (lf 811043) (lf 936838887815667748) (lf 811043) (lf 811043)) (node (lf 8486430125394151096454) (lf 129755526299716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056437) (lf 878307490923020316))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 4765048839) (lf 4765048839)) (node (lf 12819226767) (lf 103363220307976) (lf 12819226767) (lf 12819226767)) (lf 1744981) (lf 16913268928)) (node (node (lf 29139004497941) (lf 9371954879332323426328) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 7231817309306648477710) (lf 4362543129) (lf 4362543129)) (lf 106993846205060452603936802) (lf 3424565)) (node (node (lf 8043618172539877081226) (lf 16577003528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 8707800036183045177370) (lf 12953575611) (lf 12953575611)) (lf 1941613) (lf 3457393)) (node (node (lf 125906229469349) (lf 1112503470323793988) (lf 125906229469349) (lf 125906229469349)) (lf 13490512009) (lf 8389566565) (lf 878307491057238046)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135014319756378152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 15838576691) (lf 15503515783) (lf 15503515783)) (lf 1794255) (lf 1693419988264583224)) (node (node (lf 11342651529) (lf 963880284506996808) (lf 11342651529) (lf 11342651529)) (node (lf 1532083) (lf 8707502790911056789516) (lf 1532083) (lf 1532083)) (lf 14430134423) (lf 3162383)) (node (node (lf 7822230218758660702340) (lf 7084387479601361141788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078618) (lf 8707800029585975410702) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676933) (lf 3293509)) (node (node (lf 103364630315148) (lf 846775146168942612) (lf 103364630315148) (lf 103364630315148)) (node (lf 1581241) (lf 1071971067906097184) (lf 1581241) (lf 1581241)) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 1409359877) (lf 139651064365182) (lf 1409359877) (lf 1409359877)) (node (lf 1515689) (lf 6051171642093026263048) (lf 1515689) (lf 1515689)) (lf 7449747535) (lf 2072701)) (node (node (lf 1171471) (lf 117660831383638) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 9395503116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123159665246360) (lf 3490073)) (node (node (lf 18143619768341) (lf 7084360464600666636328) (lf 18143619768341) (lf 18143619768341)) (node (lf 139101174472891) (lf 90169885884436) (lf 139101174472891) (lf 139101174472891)) (lf 16040911047) (lf 3293521)) (node (node (lf 35736342749209) (lf 98417296834592) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167502018) (lf 107764756545596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 202317723713644) (lf 107212585173016))) (node (node (node (lf 11074183301) (lf 963877534721294388) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 882780298318970888) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1513271052884099144) (lf 14093884496544902529086)) (node (node (lf 1543675923) (lf 126456924405862) (lf 1543675923) (lf 1543675923)) (node (lf 1564823) (lf 108861046964236) (lf 1564823) (lf 1564823)) (lf 8523620383) (lf 3408169)) (node (node (lf 50031738740763) (lf 74774776905736) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298023808194401697948) (lf 130851816718356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7449976939) (lf 3359079)) (node (node (lf 1351717) (lf 12013830180) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8781587036667273412678) (lf 44535120453701) (lf 44535120453701)) (lf 2056439) (lf 954870333855924252))) (node (node (node (lf 10134610055) (lf 107214866874426) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 8707745983091911983112) (lf 131404458745999) (lf 131404458745999)) (lf 1531287650685304852) (lf 3252619)) (node (node (lf 83417800140907063963435012) (lf 8264852999531353325596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 891790796242812942) (lf 8120639513) (lf 8120639513)) (lf 1876069) (lf 3408183)) (node (node (lf 33537319477275) (lf 1112497969007476748) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325103) (lf 882795691481792544) (lf 12819325103) (lf 12819325103)) (lf 1639371844329750628) (lf 3473779)) (node (node (lf 6641602578041397330052) (lf 1071964470836232243) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912455598217) (lf 7852433461) (lf 1008913529518686238)))) (node (node (node (node (lf 1335429) (lf 107214867365946) (lf 1335429) (lf 1335429)) (node (lf 1333096278779019300) (lf 15972810803) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1925315) (lf 8389615707)) (node (node (lf 1155211) (lf 109964249989192) (lf 1155211) (lf 1155211)) (node (lf 33538930286613) (lf 7674512144379207122956) (lf 33538930286613) (lf 33538930286613)) (lf 15101255893) (lf 3293455)) (node (node (lf 2080579607) (lf 954848890963263516) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 7231817312605183361044) (lf 68723839311931) (lf 68723839311931)) (lf 15369543845) (lf 3227975)) (node (node (lf 18144022421519) (lf 936830094340128788) (lf 18144022421519) (lf 18144022421519)) (node (lf 680003) (lf 103365099356196) (lf 680003) (lf 680003)) (lf 110621361578709332567834702) (lf 3441023))) (node (node (node (lf 2483134469) (lf 900827139535339566) (lf 2483134469) (lf 2483134469)) (node (lf 163834346553390) (lf 78074452492296) (lf 163834346553390) (lf 163834346553390)) (lf 5302181903) (lf 1711436586065756220)) (node (node (lf 10671480967) (lf 1035951072684589152) (lf 10671480967) (lf 10671480967)) (node (lf 417831) (lf 90169349013516) (lf 417831) (lf 417831)) (lf 1007707) (lf 3277083)) (node (node (lf 31337759285257) (lf 1135006073687605300) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 103364025614356) (lf 139100906021021) (lf 139100906021021)) (lf 131407143297191) (lf 3473749)) (node (node (lf 10625612834976808796184) (lf 135803645329440) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8412670172895966150788) (lf 129754989428796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1007733) (lf 756690508633669660))) (node (node (node (lf 1006706695) (lf 1035935128759353396) (lf 1006706695) (lf 1006706695)) (node (lf 4228243471) (lf 1062924286098145288) (lf 4228243471) (lf 4228243471)) (lf 1728595) (lf 1148555360443678910)) (node (node (lf 82814444134824463330082835) (lf 13087211632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2023575) (lf 8781587004781436207116) (lf 2023575) (lf 2023575)) (lf 12913153246644708950046) (lf 3162411)) (node (node (lf 10404369013426501156891) (lf 1112496869227397128) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592303) (lf 10335027226) (lf 4362592303) (lf 4362592303)) (lf 909419) (lf 3195245)) (node (node (lf 10773348927599102173218) (lf 1112496872717058108) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1477224663142154308) (lf 130855843250256) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1859795) (lf 1035935127148740636))) (node (node (node (lf 13356032135) (lf 900827140743299136) (lf 13356032135) (lf 13356032135)) (node (lf 1433769) (lf 8781541966586139164680) (lf 1433769) (lf 1433769)) (lf 14295916693) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 6862945485923151052828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526425) (lf 1071934784021987342) (lf 12953526425) (lf 12953526425)) (lf 59930162274341) (lf 3277117)) (node (node (lf 18143888187405) (lf 16577036300) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 1071946878649925664) (lf 17114325167) (lf 17114325167)) (lf 139104127639781) (lf 3375481)) (node (node (lf 8412526040113556504708) (lf 936857582130823238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1712329) (lf 16443547861) (lf 1144021518340046878))))) (node (node (node (node (node (lf 155653) (lf 878307491728326696) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 16577511494) (lf 6912548903) (lf 6912548903)) (lf 1486246157188972610) (lf 1040503)) (node (node (lf 9740061028098481635332) (lf 1026927930309902400) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105564794618024) (lf 130851011411976) (lf 105564794618024) (lf 105564794618024)) (lf 134704470204565) (lf 3326217)) (node (node (lf 99516071190661) (lf 864785696924631068) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124059) (lf 7305793436785970806798) (lf 4094124059) (lf 4094124059)) (lf 15906676963) (lf 3440961)) (node (node (lf 103914386186389) (lf 1112496869630050318) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 13153894432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1067481769849749676) (lf 3506553))) (node (node (node (lf 1597575) (lf 123158389948512) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 6051162634893771505672) (lf 11342766217) (lf 11342766217)) (lf 15906513101) (lf 17114833147)) (node (node (lf 17985282052) (lf 116561319690324) (lf 17985282052) (lf 17985282052)) (node (lf 103916265447589) (lf 7674539165976971395084) (lf 103916265447589) (lf 103916265447589)) (lf 15101239497) (lf 3195157)) (node (node (lf 14429659287) (lf 1008892086491807772) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 882786895388737556) (lf 68723839311925) (lf 68723839311925)) (lf 1892455) (lf 3195211)) (node (node (lf 87421577519247) (lf 98416625713178) (lf 87421577519247) (lf 87421577519247)) (node (lf 1859779) (lf 7674737337554715590692) (lf 1859779) (lf 1859779)) (lf 1144045712696983758) (lf 878304192119652376))) (node (node (node (lf 9463472261) (lf 107214061633582) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 7305577260705321746440) (lf 15906218149) (lf 15906218149)) (lf 16040730831) (lf 16980549869)) (node (node (lf 1171593) (lf 125353654681700) (lf 1171593) (lf 1171593)) (node (lf 1515687) (lf 8781496932788888633356) (lf 1515687) (lf 1515687)) (lf 16846119067) (lf 3326241)) (node (node (lf 10268893333) (lf 1035945570093285462) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472861) (lf 8707745989688981749780) (lf 139101174472861) (lf 139101174472861)) (lf 15369576617) (lf 3318163)) (node (node (lf 303139) (lf 129749620252704) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 8781541999571487998020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007667) (lf 878297595318222876))) (node (node (node (lf 2617368583) (lf 878307492936286266) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 90169080578056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14430150867) (lf 17047716064)) (node (node (lf 7748434236364146507923) (lf 774704908015468568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 7674512145478718750734) (lf 3825639449) (lf 3825639449)) (lf 1843409) (lf 3408175)) (node (node (lf 8043492070650799079562) (lf 9127223304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341883) (lf 7674737332057157451802) (lf 8523341883) (lf 8523341883)) (lf 16846266603) (lf 3309935)) (node (node (lf 125906229436579) (lf 1071960072789655603) (lf 125906229436579) (lf 125906229436579)) (lf 14027399367) (lf 8121131109) (lf 1144021518205829148)))) (node (node (node (node (lf 548871) (lf 1026927928699289640) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 13959618640) (lf 15503532199) (lf 15503532199)) (lf 1925325) (lf 2023655)) (node (node (lf 9740205152083657170948) (lf 1135014321366990912) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 417827) (lf 7305550241306580729868) (lf 417827) (lf 417827)) (lf 5839052823) (lf 3260685)) (node (node (lf 6641530511650192507012) (lf 7084360458003596869660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004373065261234) (lf 108861181181966) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 130307497681061) (lf 3178821)) (node (node (lf 103364630364308) (lf 16577052686) (lf 103364630364308) (lf 103364630364308)) (node (lf 1581247) (lf 13288128544) (lf 1581247) (lf 1581247)) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 13087637616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 76974940848136) (lf 101716168319113) (lf 101716168319113)) (lf 15906480269) (lf 17114816731)) (node (node (lf 13758603405) (lf 1008923977362178134) (lf 13758603405) (lf 13758603405)) (node (lf 134702322458773) (lf 882782497342226444) (lf 134702322458773) (lf 134702322458773)) (lf 123159665344712) (lf 3326229)) (node (node (lf 14429642887) (lf 8486285987109820284958) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 6936714443421567451156) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 13208400238163494748198) (lf 3178833)) (node (node (lf 104464276209814) (lf 936833392875012122) (lf 104464276209814) (lf 104464276209814)) (node (lf 11953940559313576148996) (lf 129753378816036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1144045712428351662) (lf 1008889885857701912))) (node (node (node (lf 10000375941) (lf 878307492533633076) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 84671522357256) (lf 103915460010125) (lf 103915460010125)) (lf 1712209) (lf 1139548161054703804)) (node (node (lf 1712265) (lf 1144039659006836836) (lf 1712265) (lf 1712265)) (node (lf 1466535) (lf 8707745985290935238668) (lf 1466535) (lf 1466535)) (lf 6510305311) (lf 3260709)) (node (node (lf 12416393353) (lf 806225706286743560) (lf 12416393353) (lf 12416393353)) (node (lf 139100905906333) (lf 114359142055956) (lf 139100905906333) (lf 139100905906333)) (lf 15436677288) (lf 3391845)) (node (node (lf 11208532131) (lf 936847139790258212) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 130855037943876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007267) (lf 900805696709787676))) (node (node (node (lf 10134560903) (lf 1026922978950807610) (lf 10134560903) (lf 10134560903)) (node (lf 16040583343) (lf 7305793433487435923464) (lf 16040583343) (lf 16040583343)) (lf 46734814781461) (lf 3162371)) (node (node (lf 46731190542357) (lf 6198817663272125448220) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 84671925010446) (lf 8120705081) (lf 8120705081)) (lf 15504023779) (lf 3506485)) (node (node (lf 1286173) (lf 1062947927477813256) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 8781587012478017601562) (lf 12953575599) (lf 12953575599)) (lf 62129722712165) (lf 3482023)) (node (node (lf 125906229502117) (lf 13153894451) (lf 125906229502117) (lf 125906229502117)) (lf 13490512009) (lf 8389566549) (lf 900827138461597726)))) (node (node (node (node (lf 1106053) (lf 1144021519011135528) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 15839158380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925327) (lf 206716307161144)) (node (node (lf 13490135177) (lf 1026930679290298440) (lf 13490135177) (lf 13490135177)) (node (lf 1466531) (lf 8781289767206029213708) (lf 1466531) (lf 1466531)) (lf 14430036119) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 837755300114546716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 129751902421006) (lf 1548349) (lf 1548349)) (lf 15906676901) (lf 3342661)) (node (node (lf 1302559) (lf 882803943187972116) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 15838576672) (lf 1597507) (lf 1597507)) (lf 69826572574767) (lf 3539325))) (node (node (node (lf 2483101701) (lf 878300895061114926) (lf 2483101701) (lf 2483101701)) (node (lf 1384585) (lf 7231763262812585050120) (lf 1384585) (lf 1384585)) (lf 5436465167) (lf 68727329366077)) (node (node (lf 1216014782356905990) (lf 1135024766928781398) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 9002839869819446395028) (lf 1071933684510359564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123159531028632) (lf 3162395)) (node (node (lf 18143619768329) (lf 837768498280611892) (lf 18143619768329) (lf 18143619768329)) (node (lf 139100906021045) (lf 8707601874500905631764) (lf 139100906021045) (lf 139100906021045)) (lf 16040911015) (lf 3342673)) (node (node (lf 53328528793625) (lf 108856349188128) (lf 53328528793625) (lf 53328528793625)) (node (lf 7822338331541218279556) (lf 8781532987974186729532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1657386792662171728) (lf 107212585238552))) (node (node (node (lf 13221666949) (lf 1008913530995081268) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 891787497707929608) (lf 1433647) (lf 1433647)) (lf 1513271053890756686) (lf 17114816751)) (node (node (lf 1812111379) (lf 1135033563021803622) (lf 1812111379) (lf 1812111379)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615)) (lf 8523571231) (lf 3424553)) (node (node (lf 50031738707987) (lf 806234502379896840) (lf 50031738707987) (lf 50031738707987)) (node (lf 9298023808194401632412) (lf 8781713109969049321492) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8255283307) (lf 3408231)) (node (node (lf 29139809902627) (lf 16577232932) (lf 29139809902627) (lf 29139809902627)) (node (lf 40136939708425) (lf 129755660517446) (lf 40136939708425) (lf 40136939708425)) (lf 2056419) (lf 963877533110681628))) (node (node (node (lf 11208351879) (lf 107214866939962) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7674737322161552801800) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12544308434414017740820) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 711654511084814364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 936826793187606542) (lf 12953526453) (lf 12953526453)) (lf 59930162520133) (lf 3424567)) (node (node (lf 15944730714125) (lf 9395658764) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 936838887815544864) (lf 12819325087) (lf 12819325087)) (lf 1639378441600868458) (lf 3506547)) (node (node (lf 8412526040113757855906) (lf 1071964475467087940) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1646789) (lf 16980549861) (lf 1026927928028200990)))) (node (node (node (node (lf 1597573) (lf 107215270019136) (lf 1597573) (lf 1597573)) (node (lf 1333096278779019272) (lf 15973376110) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1925339) (lf 8389615675)) (node (node (lf 1171595) (lf 1135017070347386952) (lf 1171595) (lf 1171595)) (node (lf 33538661720085) (lf 81373255860236) (lf 33538661720085) (lf 33538661720085)) (lf 14430150809) (lf 3326223)) (node (node (lf 5838675991) (lf 9298113862040845713436) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 7674539170375017906196) (lf 33539064504349) (lf 33539064504349)) (lf 134706081079493) (lf 3342663)) (node (node (lf 2214846487) (lf 1112503467102568468) (lf 2214846487) (lf 2214846487)) (node (lf 811075) (lf 7305793448880598712356) (lf 811075) (lf 811075)) (lf 110620845065368920025317422) (lf 3473791))) (node (node (node (lf 4630618117) (lf 954870335063883822) (lf 4630618117) (lf 4630618117)) (node (lf 163834346553378) (lf 666607513789169672) (lf 163834346553378) (lf 163834346553378)) (lf 909391) (lf 1711436586065690684)) (node (node (lf 11745353871) (lf 123158389522528) (lf 11745353871) (lf 11745353871)) (node (lf 516135) (lf 8707601870102859120652) (lf 516135) (lf 516135)) (lf 745499) (lf 3293467)) (node (node (lf 31338296188937) (lf 864793394579767354) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115557138605) (lf 8781496937186935144468) (lf 106115557138605) (lf 106115557138605)) (lf 9076870067985174806694) (lf 3490133)) (node (node (lf 10625756950164884652056) (lf 417824) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630279) (lf 130854501072956) (lf 1630279) (lf 1630279)) (lf 958563) (lf 878294296783290396))) (node (node (node (lf 1543577607) (lf 107214464221236) (lf 1543577607) (lf 1543577607)) (node (lf 7449600047) (lf 1071931485487104008) (lf 7449600047) (lf 7449600047)) (lf 5839167571) (lf 17114833121)) (node (node (lf 10134659219) (lf 138551552344176) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361316282518) (lf 129751768203276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 12913288357932333383710) (lf 3195179)) (node (node (lf 10404369013426366930962) (lf 891811141637423112) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362592287) (lf 90170288537626) (lf 4362592287) (lf 4362592287)) (lf 876643) (lf 3244397)) (node (node (lf 10773348921001831055364) (lf 12616958003) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477220814650114056) (lf 130857722298476) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1859763) (lf 107212853608476))) (node (node (node (lf 7305658333200028598407) (lf 954870336271843392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581231) (lf 114358336749576) (lf 1581231) (lf 1581231)) (lf 117112149942421) (lf 3383707)) (node (node (lf 83418980840616371656237060) (lf 7822176177757792567324) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416524441) (lf 7231862345302922264590) (lf 12416524441) (lf 12416524441)) (lf 64328208785445) (lf 3309885)) (node (node (lf 33537319477269) (lf 806225706689396750) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325151) (lf 882808885621522464) (lf 17114325151) (lf 17114325151)) (lf 139104127590605) (lf 3408249)) (node (node (lf 8412526040113757855876) (lf 1112503470458011718) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14027399305) (lf 16443547829) (lf 107213927809064))))) (node (node (node (node (node (lf 286725) (lf 900827139132686376) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 1062958370958917683) (lf 6912598055) (lf 6912598055)) (lf 1695949) (lf 974951)) (node (node (lf 9740205143286557491204) (lf 1035935129564659776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 639588115048153100) (lf 1466419) (lf 1466419)) (lf 1098995421161226388) (lf 3178765)) (node (node (lf 117110136316053) (lf 1008900885000749084) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 107761669537806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369789637) (lf 3473729)) (node (node (lf 103914386186381) (lf 9529876494) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047669792) (lf 1062957271447273504) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 1135037413930401964) (lf 3539321))) (node (node (node (lf 1335443) (lf 125355869429860) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 7231754255613330292744) (lf 12416524453) (lf 12416524453)) (lf 14027432077) (lf 16980599019)) (node (node (lf 17985404941) (lf 116561319755860) (lf 17985404941) (lf 17985404941)) (node (lf 101716973625493) (lf 84671790792716) (lf 101716973625493) (lf 101716973625493)) (lf 15101239449) (lf 3227925)) (node (node (lf 10671546515) (lf 9371954881531346681884) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311901) (lf 936830091722489876) (lf 68723839311901) (lf 68723839311901)) (lf 61029808365639) (lf 3260747)) (node (node (lf 105014032031887) (lf 806234503587856410) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 1144045712696983726) (lf 878307490654584856))) (node (node (node (lf 10000343173) (lf 1135014320159031342) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 7674512142180183867400) (lf 12684992653) (lf 12684992653)) (lf 16040714439) (lf 16980549821)) (node (node (lf 1712271) (lf 125357412778084) (lf 1712271) (lf 1712271)) (node (lf 1515671) (lf 7305793435686459179020) (lf 1515671) (lf 1515671)) (lf 137453652033690) (lf 3178789)) (node (node (lf 10268893321) (lf 114361222750288) (lf 10268893321) (lf 10268893321)) (node (lf 103915996946589) (lf 8781532965983954173972) (lf 103915996946589) (lf 103915996946589)) (lf 15436906696) (lf 3514795)) (node (node (lf 6644080675) (lf 129750358917152) (lf 6644080675) (lf 6644080675)) (node (lf 8486466157489772093634) (lf 114362363281476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 111830139851395718072385586) (lf 878300893853155356))) (node (node (node (lf 4764852231) (lf 900827140340645946) (lf 4764852231) (lf 4764852231)) (node (lf 11745419407) (lf 8781388844198808289288) (lf 11745419407) (lf 11745419407)) (lf 14698586323) (lf 17047716032)) (node (node (lf 1220629) (lf 810742501127651352) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 81373390077966) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 3440943)) (node (node (lf 8043618172539944263818) (lf 12013600776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228243487) (lf 108861986488346) (lf 4228243487) (lf 4228243487)) (lf 16040943843) (lf 3375473)) (node (node (lf 99517413531813) (lf 1112497972765573188) (lf 99517413531813) (lf 99517413531813)) (lf 14027399367) (lf 8121131093) (lf 107213927727134)))) (node (node (node (node (lf 286739) (lf 107213658914856) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 16577593424) (lf 15503515811) (lf 15503515811)) (lf 1679499) (lf 2023639)) (node (node (lf 110511187370119) (lf 1144021520621748288) (lf 110511187370119) (lf 110511187370119)) (node (lf 417811) (lf 7674485122781442850828) (lf 417811) (lf 417811)) (lf 12618104419007622332438) (lf 3293453)) (node (node (lf 7822122132367603810436) (lf 7379508363183486566428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150620029082) (lf 8707754993589701623822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 125909316706469) (lf 3195205)) (node (node (lf 103364630364300) (lf 98416223059988) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559225) (lf 13959299104) (lf 12953559225) (lf 12953559225)) (lf 69826572574827) (lf 3391869))) (node (node (node (lf 1089541) (lf 13087637624) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 8781280757807751200776) (lf 12416524453) (lf 12416524453)) (lf 5436465223) (lf 17114816699)) (node (node (lf 95118293049477) (lf 1026938375871692886) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 891789696731185164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123159665344664) (lf 3227927)) (node (node (lf 7895918115861830975622) (lf 783713204097630238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187757) (lf 7231862348601457147924) (lf 106115557187757) (lf 106115557187757)) (lf 16040911075) (lf 3211601)) (node (node (lf 104464276209806) (lf 10335182874) (lf 104464276209806) (lf 104464276209806)) (node (lf 11953940565910645915652) (lf 130852890460196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856946257) (lf 1026927927625547800))) (node (node (node (lf 11074117765) (lf 900827139937992756) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 738665108095631368) (lf 130303739076749) (lf 130303739076749)) (lf 62128917192777) (lf 2089087)) (node (node (lf 114358739894408) (lf 1144039662764933220) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466519) (lf 8781532961585907662860) (lf 1466519) (lf 1466519)) (lf 8523620439) (lf 3309861)) (node (node (lf 828746454143238280) (lf 806229004821676040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084401006900703232156) (lf 8781587009179482718228) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15302459560) (lf 3457381)) (node (node (lf 15235063971) (lf 936838890433151012) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 114362497499206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007251) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 1026927929907249210) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 7674728314962298044424) (lf 16040452239) (lf 16040452239)) (lf 64327135043605) (lf 3195139)) (node (node (lf 46732801155093) (lf 774706007795548188) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 738668406630514702) (lf 3825541145) (lf 3825541145)) (lf 15504007331) (lf 3522869)) (node (node (lf 18143888236565) (lf 806222408020246540) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 129752707727386) (lf 12953575583) (lf 12953575583)) (lf 68727060930667) (lf 3359091)) (node (node (lf 125905692565637) (lf 13154803780) (lf 125905692565637) (lf 125905692565637)) (lf 14027399365) (lf 8389566517) (lf 954870333990141982)))) (node (node (node (node (lf 1138821) (lf 107214062059566) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 15838666860) (lf 1384489) (lf 1384489)) (lf 1695883) (lf 2056315)) (node (node (lf 13490266249) (lf 1035937878545055816) (lf 13490266249) (lf 13490266249)) (node (lf 1466515) (lf 6051198665889813790732) (lf 1466515) (lf 1466515)) (lf 118211661586583) (lf 3244303)) (node (node (lf 7822230220957885309060) (lf 9297996768450533867548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 130851414065166) (lf 35738222026805) (lf 35738222026805)) (lf 16443547845) (lf 3162439)) (node (node (lf 18144022454287) (lf 1112496870032703508) (lf 18144022454287) (lf 18144022454287)) (node (lf 565315) (lf 15972810784) (lf 565315) (lf 565315)) (lf 69826438324271) (lf 3359103))) (node (node (node (lf 4630585349) (lf 878304193596047406) (lf 4630585349) (lf 4630585349)) (node (lf 163831125229602) (lf 7305550239107557474312) (lf 163831125229602) (lf 163831125229602)) (lf 647239) (lf 1711436586065756268)) (node (node (lf 1216014783430647814) (lf 1144031966183538774) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857884217955877012) (lf 7231862344203410636812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1794139) (lf 3195163)) (node (node (lf 18143619751945) (lf 864790096044884020) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399599773) (lf 7231970434992514236436) (lf 103916399599773) (lf 103916399599773)) (lf 15503777959) (lf 3375445)) (node (node (lf 53330676293663) (lf 114354578415648) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412634141899923931268) (lf 108864268189756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 202317723713616) (lf 1135014318682636312))) (node (node (node (lf 13221798021) (lf 1026919680415924276) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 936823494652723208) (lf 3154436111) (lf 3154436111)) (lf 15101206729) (lf 17114816703)) (node (node (lf 1812127763) (lf 1144040762276560998) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 8781541968785162420236) (lf 1368215) (lf 1368215)) (lf 8523538463) (lf 3457321)) (node (node (lf 10404224882845128286226) (lf 846775145363636232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9298023808193998979228) (lf 882790193923620890) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 893035) (lf 3424615)) (node (node (lf 55528894308389) (lf 1071946878650048548) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 130855172161606) (lf 44535120453641) (lf 44535120453641)) (lf 2056403) (lf 1026906486276390940))) (node (node (node (lf 13355835527) (lf 1135014320964337722) (lf 13355835527) (lf 13355835527)) (node (lf 1433773) (lf 108860778528776) (lf 1433773) (lf 1433773)) (lf 1531287650685190164) (lf 3326211)) (node (node (lf 83418980840616371656237074) (lf 9371657643955939688476) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416622761) (lf 9529720846) (lf 12416622761) (lf 12416622761)) (lf 55531981545509) (lf 3522871)) (node (node (lf 33537051025429) (lf 12013633548) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 11006148640) (lf 17114325179) (lf 17114325179)) (lf 1639378441399517284) (lf 3539315)) (node (node (lf 8412490009117514285188) (lf 1112519962998456388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13490495625) (lf 16980549845) (lf 107212987891742)))) (node (node (node (node (lf 1138823) (lf 109964250415176) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 15972884590) (lf 92919941079177) (lf 92919941079177)) (lf 1925259) (lf 8523833451)) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 8707529812508821061644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101255881) (lf 3391763)) (node (node (lf 5838659603) (lf 8265105201110486532124) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 84672327663636) (lf 68723570860085) (lf 68723570860085)) (lf 130307497435301) (lf 3408201)) (node (node (lf 2214846479) (lf 9932529684) (lf 2214846479) (lf 2214846479)) (node (lf 1614019) (lf 7674728330355460833316) (lf 1614019) (lf 1614019)) (lf 110621361574202983892762670) (lf 878287699444989976))) (node (node (node (lf 2483200005) (lf 1026927929101942830) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965370914) (lf 6051198663690790535176) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 647183) (lf 1711436585663037500)) (node (node (lf 7600842271574514024582) (lf 1135030264486920288) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123072213014) (lf 8781388846397831544844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6107586587) (lf 3178785)) (node (node (lf 10330428900450345598996) (lf 1135009372222488634) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557138589) (lf 7305793440084505690132) (lf 106115557138589) (lf 106115557138589)) (lf 15504023753) (lf 3424599)) (node (node (lf 10625756967207516225564) (lf 1466400) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217821735768226848834) (lf 7674737355146901635140) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 958515) (lf 94568470110236))) (node (node (node (lf 2617319431) (lf 107214464286772) (lf 2617319431) (lf 2617319431)) (node (lf 7449468943) (lf 7231862342004387381256) (lf 7449468943) (lf 7449468943)) (lf 6107603027) (lf 17114833089)) (node (node (lf 10403094675) (lf 139651063988336) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 130851279847436) (lf 1515577) (lf 1515577)) (lf 12913288357932064948254) (lf 3244331)) (node (node (lf 102815008792731) (lf 1112497968739041288) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523358271) (lf 103364428267546) (lf 8523358271) (lf 8523358271)) (lf 1007723) (lf 3309933)) (node (node (lf 10773348927598900822020) (lf 12617932860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 13490512069) (lf 9224480056518695862450) (lf 85771236081692))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 1417385) (lf 8707800026287440527368) (lf 1417385) (lf 1417385)) (lf 16443416773) (lf 3178761)) (node (node (lf 99516071190675) (lf 7895963154052764991516) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845361676440) (lf 7674584203072756809742) (lf 864792845361676440) (lf 864792845361676440)) (lf 13134604257418382426180) (lf 3350935)) (node (node (lf 33537319477261) (lf 98415820406798) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581121) (lf 12616957984) (lf 1581121) (lf 1581121)) (lf 139104127590573) (lf 3424633)) (node (node (lf 1368103) (lf 13288128563) (lf 1368103) (lf 1368103)) (lf 1646729) (lf 16443416757) (lf 878297596123529256))))) (node (node (node (node (node (lf 155655) (lf 954870334661230632) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 13959299123) (lf 11342766243) (lf 11342766243)) (lf 1679555) (lf 974935)) (node (node (lf 9740205152082650513412) (lf 107215269527616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 434227) (lf 6051171644292049518604) (lf 434227) (lf 434227)) (lf 1761367) (lf 3195149)) (node (node (lf 99516339626117) (lf 94568469889052) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001394393243) (lf 8781532962685419290638) (lf 138001394393243) (lf 138001394393243)) (lf 15369789605) (lf 3522881)) (node (node (lf 103914386137229) (lf 12013649934) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187618913452064) (lf 1071964470836232224) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 1135037413527748780) (lf 3187075))) (node (node (node (lf 1597587) (lf 125357413204068) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 7305541231908302716936) (lf 11342749833) (lf 11342749833)) (lf 15906480325) (lf 16980599003)) (node (node (lf 147336437276676) (lf 1135023667417153620) (lf 147336437276676) (lf 147336437276676)) (node (lf 134702591025301) (lf 738667307118886924) (lf 134702591025301) (lf 134702591025301)) (lf 14295834777) (lf 3277077)) (node (node (lf 14429642899) (lf 1144000075715772444) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 9932374036) (lf 68723570810909) (lf 68723570810909)) (lf 61029808136231) (lf 3293515)) (node (node (lf 855771350710796430) (lf 846775146571595802) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042054213) (lf 114360215797796) (lf 55531042054213) (lf 55531042054213)) (lf 1076488969238724782) (lf 900827138058944536))) (node (node (node (lf 11074084997) (lf 1144021519413788718) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 81372987424776) (lf 15906349229) (lf 15906349229)) (lf 13893165199) (lf 16980484285)) (node (node (lf 1155209) (lf 1135032459752079460) (lf 1155209) (lf 1155209)) (node (lf 2023609) (lf 7674728317161321299980) (lf 2023609) (lf 2023609)) (lf 6510305367) (lf 3195173)) (node (node (lf 10268876937) (lf 2023475) (lf 10268876937) (lf 10268876937)) (node (lf 139100905971885) (lf 7674737328758622568468) (lf 139100905971885) (lf 139100905971885)) (lf 15436906664) (lf 3309923)) (node (node (lf 319523) (lf 130849266098208) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 8707800059272789360708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023669) (lf 878304192388087836))) (node (node (node (lf 4764917767) (lf 954870335869190202) (lf 4764917767) (lf 4764917767)) (node (lf 16040452263) (lf 7231970428395444469768) (lf 16040452263) (lf 16040452263)) (lf 8043744303020015894674) (lf 17047486656)) (node (node (lf 46730922074131) (lf 94568201519128) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543145) (lf 8707529813608332689422) (lf 4362543145) (lf 4362543145)) (lf 7181475939) (lf 3391797)) (node (node (lf 8043618171440365453450) (lf 9127780360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 114359544709146) (lf 8523341871) (lf 8523341871)) (lf 16846282987) (lf 3441009)) (node (node (lf 125905692598437) (lf 936856486645727300) (lf 125905692598437) (lf 125905692598437)) (lf 1646791) (lf 8121131061) (lf 878304192522305566)))) (node (node (node (node (lf 548883) (lf 107213658980392) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1112519963803762768) (lf 15503581351) (lf 15503581351)) (lf 1695939) (lf 206716307161204)) (node (node (lf 11342520453) (lf 954873085252239432) (lf 11342520453) (lf 11342520453)) (node (lf 1482931) (lf 78074720927756) (lf 1482931) (lf 1482931)) (lf 14430134471) (lf 3326221)) (node (node (lf 7822230220957885309074) (lf 9297969746852769595420) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126003273486450842) (lf 114358739402766) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443613413) (lf 3227973)) (node (node (lf 846763051944411276) (lf 806234503185203220) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581245) (lf 1062963868517138464) (lf 1581245) (lf 1581245)) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 872488965) (lf 138551552737404) (lf 872488965) (lf 872488965)) (node (lf 11342749833) (lf 639585916024897544) (lf 11342749833) (lf 11342749833)) (lf 663631) (lf 16846250171)) (node (node (lf 7527046286980775231620) (lf 1035945575126450262) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 936825693675978764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 117661972889752) (lf 3375385)) (node (node (lf 1253401) (lf 9371729702649489375262) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 7674584206371291693076) (lf 106115557187741) (lf 106115557187741)) (lf 15504007367) (lf 3244369)) (node (node (lf 104464276177038) (lf 12013748250) (lf 104464276177038) (lf 104464276177038)) (node (lf 125908377182341) (lf 7305793462074738245692) (lf 125908377182341) (lf 125908377182341)) (lf 1657386792662171728) (lf 1035935126880305176))) (node (node (node (lf 13221601413) (lf 954870335466537012) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 846751500763136008) (lf 130304812884109) (lf 130304812884109)) (lf 1513262256791076936) (lf 8523833455)) (node (node (lf 1204243) (lf 126456924340326) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 7674737324360576057356) (lf 1564839) (lf 1564839)) (lf 6510272543) (lf 3375401)) (node (node (lf 1269787) (lf 74770213502984) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401697964) (lf 129752305074196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1925227) (lf 3506533)) (node (node (lf 1017911383462019235) (lf 11006271524) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 8707800060372300988486) (lf 1646665) (lf 1646665)) (lf 2007219) (lf 954848892238331932))) (node (node (node (lf 13355786375) (lf 1035935129162006586) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 107761266884616) (lf 131403384938639) (lf 131403384938639)) (lf 1531287650685304900) (lf 3227907)) (node (node (lf 46732801187861) (lf 7895918118056491204636) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 882783596853854222) (lf 8120639529) (lf 8120639529)) (lf 8634112179769926238370) (lf 3359031)) (node (node (lf 18143888236557) (lf 1112496869495832588) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 130852219371546) (lf 17114341567) (lf 17114341567)) (lf 68727060930661) (lf 3391859)) (node (node (lf 125906229436549) (lf 16577495108) (lf 125906229436549) (lf 125906229436549)) (lf 14027399365) (lf 7852564565) (lf 963877533244899358)))) (node (node (node (node (lf 1204357) (lf 107214464712756) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 16577822828) (lf 31338833158153) (lf 31338833158153)) (lf 1794243) (lf 8523849851)) (node (node (lf 7379454317793297612932) (lf 109964249923656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 1108003719927611542) (lf 3260687)) (node (node (lf 1237015) (lf 9298023790048298139676) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 8781713106670514438158) (lf 35738222026781) (lf 35738222026781)) (lf 16443547813) (lf 3211591)) (node (node (lf 2214846491) (lf 936847138716516372) (lf 2214846491) (lf 2214846491)) (node (lf 581699) (lf 7231970443788607258660) (lf 581699) (lf 581699)) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 1409392645) (lf 878307492130979886) (lf 1409392645) (lf 1409392645)) (node (lf 163834346455074) (lf 7674485120582419595272) (lf 163834346455074) (lf 163834346455074)) (lf 7449731143) (lf 14020088513050675347516)) (node (node (lf 1216014783430770703) (lf 1026943873429831776) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 516147) (lf 7674584201973245181964) (lf 516147) (lf 516147)) (lf 745555) (lf 3244315)) (node (node (lf 31338296188949) (lf 1026919682630516788) (lf 31338296188949) (lf 31338296188949)) (node (lf 139100906021037) (lf 7305757411287486660628) (lf 139100906021037) (lf 139100906021037)) (lf 131407143526599) (lf 3391829)) (node (node (lf 35736342732825) (lf 114357195898912) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 114361826410556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 202317723697232) (lf 878288799225069596))) (node (node (node (lf 1105927) (lf 1026927929504596020) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 9127067656) (lf 7449468967) (lf 7449468967)) (lf 1008921229322191048) (lf 17114718399)) (node (node (lf 5570256915) (lf 9329115248) (lf 5570256915) (lf 5570256915)) (node (lf 2023591) (lf 114358605185036) (lf 2023591) (lf 2023591)) (lf 12913288357932333449294) (lf 3522857)) (node (node (lf 10404368998033204142098) (lf 882803942382665736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592315) (lf 936833390257373210) (lf 4362592315) (lf 4362592315)) (lf 8255299691) (lf 3457383)) (node (node (lf 10773132748219717271556) (lf 882808893070671932) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535120437257) (lf 129756331606096) (lf 44535120437257) (lf 44535120437257)) (lf 2056371) (lf 1026927927893983260))) (node (node (node (lf 13355901063) (lf 1144021520219095098) (lf 13355901063) (lf 13355901063)) (node (lf 12953444521) (lf 8707754990291166740488) (lf 12953444521) (lf 12953444521)) (lf 14295916741) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 774711505353768988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 1062927584633028622) (lf 12416622745) (lf 12416622745)) (lf 64328745918533) (lf 3359035)) (node (node (lf 33537051025421) (lf 9396215820) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 1062939679260966944) (lf 12819226783) (lf 12819226783)) (lf 1639378441600868452) (lf 3252619)) (node (node (lf 8412526037914533249156) (lf 936857586157355078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13490495625) (lf 16980549813) (lf 1135014319085289502)))) (node (node (node (node (lf 1204359) (lf 116561320181844) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 16577839214) (lf 11342766245) (lf 11342766245)) (lf 8634058124478226382986) (lf 8255266875)) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 8781316788803793485836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101255833) (lf 3522835)) (node (node (lf 84023517438318590189256710) (lf 963856090218020892) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860061) (lf 8781343814799604269076) (lf 68723570860061) (lf 68723570860061)) (lf 134705543946405) (lf 3539273)) (node (node (lf 4228128799) (lf 12013699092) (lf 4228128799) (lf 4228128799)) (node (lf 1630403) (lf 107763145932836) (lf 1630403) (lf 1630403)) (lf 140203773452495) (lf 107213927677976))) (node (node (node (lf 4630683653) (lf 1035935128356700206) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 6936642379230459625480) (lf 12684992677) (lf 12684992677)) (lf 7449731087) (lf 16980599021)) (node (node (lf 9597722761) (lf 1144037463741677664) (lf 9597722761) (lf 9597722761)) (node (lf 1515699) (lf 7231970430594467725324) (lf 1515699) (lf 1515699)) (lf 8255135771) (lf 3211553)) (node (node (lf 10330428896601853558792) (lf 1135012670757371968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472885) (lf 7674728321559367811092) (lf 139101174472885) (lf 139101174472885)) (lf 15504023721) (lf 3162463)) (node (node (lf 10625756967207516225560) (lf 974880) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 98530627489893313900199942) (lf 108864805060676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007715) (lf 107213927710748))) (node (node (node (lf 4764803079) (lf 1135014320561684532) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 7305649318299359805448) (lf 61026049777679) (lf 61026049777679)) (lf 5704933395) (lf 17114603713)) (node (node (lf 10403111059) (lf 138551552344184) (lf 10403111059) (lf 10403111059)) (node (lf 4362543157) (lf 8781713105571002810380) (lf 4362543157) (lf 4362543157)) (lf 1843297) (lf 3309867)) (node (node (lf 102815008776339) (lf 936847137911209992) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 7674728324857902694426) (lf 4228341807) (lf 4228341807)) (lf 16040960235) (lf 3342701)) (node (node (lf 10773348927599102173188) (lf 12617441340) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 13490512069) (lf 2007157) (lf 107212853674012))) (node (node (node (lf 22541666164743) (lf 1008913531800387648) (lf 22541666164743) (lf 22541666164743)) (node (lf 1581229) (lf 8781587002582412951560) (lf 1581229) (lf 1581229)) (lf 14295802005) (lf 3211529)) (node (node (lf 99516339658901) (lf 8264898035527627112476) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 90169483231246) (lf 1531963) (lf 1531963)) (lf 13134604257418382426148) (lf 3375425)) (node (node (lf 33537050976269) (lf 806234502782550030) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010401) (lf 891820483057057824) (lf 35738222010401) (lf 35738222010401)) (lf 1135037413930598604) (lf 3449251)) (node (node (lf 2751782947) (lf 13289021510) (lf 2751782947) (lf 2751782947)) (lf 745551) (lf 2023543) (lf 878300894658461736))))))
set_option maxRecDepth 524288 in
private def p23554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a370c7970dc11bce3a186f28df71d0c37d411f8eee047a337c7770cdd1c663bb87188d3f1e1c34f466b8f0e19aa392c7870e7d17163ba85c48e471dcc2e247218ee21712274c74909d11bce3a384e888071c9420146f18e46100a356c72708051a7e3908402857b1bcc15e469d8de20af208fc6ad023d036634f80d88cdb1a7406c40118cda004233ac675002119be33780108cd719ac0084bff88722ffa66dc049076931ae1ce8c6a98df02646374c6986ce31a2636c39d18d924c6177893082cb02740b24161813a05820b3c09d02cd05a604e8168879b0e7c1e643c5873e0f125f6c09b17d902f604d80bc86230a44188430f85220c3a32cc6090cb1058e04e816288cf0e8423340af813202ba1d9c39d0765038e14a80e285630a3c1584be78c162f9a29dc60b0a750f2e1cf83ca878f0e7c1e344ef874613ba1d8c39d07610ee61ce83b8876f0e741db43b5873a0ed20e7c293039d125e3068496928718044a14beb873a2faa66cc70d0cfd335e0d080b28ec71d0c3b14cd58a0a14542ee41d383a603c2343c7890d0d334e01d84f90ce11a1e34380a2999b01ac6664cd189e20854667c5230a91333603682da99973204042873785da1cda60fcc1f043133263ad85708d071bf43414cc787aa1142662c05f1901330e1fc84b0980b0af42e28c050de107ee11682da83e707ec00c81f2998317cc3254cbf85e60be4085446588ca13125e8c1a305b52d5e006815a955f10d45e84759955e05f43ac4aaf955e05dc5ab46bb8ce61aea37ac2bd0e121bd235ac7890d6932f65c6817116cd32ee3be860e997315342a584eb0a7532de1ce8421076532d65608b7d02de2d72659c67f19631e243434c9f873a01541da4bef85222fba36ccc9f0db132be32b82710b510c361488373061932b6656817d02e22a92656cab102ee2d62655c291061932a628c81f68eab1dfc3aa476f8ede1712653c04b030203740894ca5804207d2551c02103e11d660b88aa28d471d643c4872c81171e243514089811600040444ca381f21a963bb86a49943034c0ad4c9f8f0e1c2a39ec77f0e790c2e148830a8d671acc3c386bc8d871bf43614c9d883e326e2b385650bb932661ce804907ea0ed25e8c42f08762f42648c42f1921325e013841e992b04bc0864c938b96174c3254c91887a2c22647c629061531561d185dc8ec30a9408843ff87fe315237cc7610df11a3e37e868e991b194c2d446c18ec21b02645c39d0852013c28c83b4991305f40524c87805e028a642c40b080a320e29885a6990300bc04346b98ec21ae263fc049012d191632086450bb931f663b80a298f711fc0864c79852a0a4c0154c7797ea15ca63ac53107be0f22625c03b189531ce01b8179014131c61018bdc8ebb1d0c3ae4c6f885202ba636c055076d31ae02483f5076d31a630b86030b261942633c28f01fe0bdc1584c6583862fca394c7290805318e386872c98c300ec62fc0a3089e317634786fd0e6530f60518689010e1a063bb86808f2b30f43ca4c5b8f121d623a8c751053d0c16144830498b31e5c3ca4c57897606840ab4c5581a6055a629cc4901453146349870d8f121c32627c685014131365fd8684989702841d48c498d1e1bf43894c478e321ddc34a4c45887201940528c4397fa02ca374c77f0dd12c8e076829e8def1e5c37b46138c02184a58ccb23152e05bc58c4c418a0617720d6c1ad053d30de1fc8456985f0a1c2f3860105ca30ba601c3790b4d1cde10c82bd18061b3a376c375186d19e633c86ec853f0a1c14f46b18f1e1cda09fc6b1027d30fe147833f05e617dc1584c3d8f2e1de261dc2ef186b180461a4c399866086a36ac76b0da930de04e82910c5a0c423c1c7030efb1dfc3be46b18d621e0a15ac28f05690c2604e8291061130d610d861118671b543b5878098630a3c17982b0985f184414e81ad8dce1dea0d4c1a905a206b233bc45b0cee1cec2384c2d83761db634387890d7d1c1e33c870686130da418447578ed61d5a33dc67b0eda17123a8c7010dcf1e3c37346ef8cf61bbc15e46d38efe1b4a357c7970ea104f609e82bd18061aba3b4c76b0ed130862eb82da803b188c2ee4015803a00546104c2b8bf60aca614c3d112b5309e0b78b268d6319dc3584c258522182431685dc855f0a3c15742b3851e0aca611c147012d30861fe8096983f1d443cb86ce945328a451283d1144d30760e582128d4f1d843534c1b85220c2c2e882da855b0a3c1564c19852218a4187493185d60b944984c1785220c2260ac2bd18061bfa609c39107160b6a3adc75b0e1f1ddc3874beb809e2faa372c263057a1b943bf86f287930e7c1e44c118f0e1b62338c0a30d1219c438783aa981f0e5427c83aa8dbf0e5427c8041075519ce33986de981b157c20f4c0b80820e541d581dd18131c44366c7430d991b6e3c486da980f02d45fbcbf70db52fce01c8bf3014530163c7876e8e2b1e1c38a4c038f2e1bba600c6d90f0e1a125ffc06501692ff634286918f0e1a425fdc7870d652fe635a8bf78f121a4a5fac75d0e861a325f9c1db0d931a243bb86c897e3182c10582da97df0dd4316830c97db112405e4beb88520ed25f4c6090b422f9e107853a97cb125c09184b297c702a40c84be18462088416d49438c0a181c4a14bdf85be0c541c04bdd89ca14a2307c6010c1d) (q (ReplayFast.packedGroup 6 0xd46b083a9075617bc0268241015e2ce44ed89df097a06045ae44838e1e120a705c03507560e542aa8c0f0de219fc39685ad0ee91d3600881c30e4f07240e387268cff017c33f8717010a021c1e082ed0e99381e5be842f1c0e2b02704c6811929381e1e780351c0b1a1c7014dbb9b76331a393c2190e4e13fa701c72d1bf1132e26580b29c03106c2c14dff89e2148c10a85468e4f1c9c3684dfd8c221e0c1c04d61806235826fdc68109071cbc6fc447b890611ea6fcc4e1089d37de34e844e99fb33f433e4ccb8db632c42aa86f1014612d40028ccb02cd354e2c385830c4a354a6fac66f0d1137ce2888d0c9be30fcc5d84def8d361cca6f6cb5d160237ae0ca80b28d3b1a0c399466d8cda1a726f4c05f1a5f00bc69741db8386076a6f3c7190e5d37965fa80a29bc731740514ddf887e377c6734ddd887a37726f0c0091b8932761cf8c9c8db3010436c8c0e9bbf19cc34c8ddd833a02da6edc01f012d376616282c1035d375e2af85a89bab1a6c3944c51806a10e41e98c8d18a20eaa3afc04f0ebd371e2fd8dc6995718a46554dd3825e0442604cc0903b51b961af86e49a8f10dc6a34dd1809610a46c74dcf8dea1e126e6c04109f20eb26e5c065087202ca6e4c493078d325601a83a9010a11a464a4ca785aa06ba3afc0dd194e1d7c6374dc783d60aba692c3f71a49363e1f98d8e9b5f11fc6d74c9d888a32726e2c555046d35ae0b38d6b02c536ae0378daa9b870b943084dc18da6086a6dfc6d9075536f61f3878c9b770dcc0b34c578d261ad462b4db98e7e18da28dcc1507011426284851b0bb936de6738bf717fd36d66ba867c839f083428c81ce87ff01641ff4db3806201646b0867f0cfa1ad434883fe9b6306546464daf87ba0eca6d6c20d09da073a6d5c3eb0f1936a60a5814505b5369e17b82b09b4b0e9c4414da381a6366a317c41f02ce18bc1854da187660ed42828d069b3f0a5c0ee41e383c600aa636c51918d90a76170829c9b3b053416081aa9b37065c0abc4bb02ad074e0e9866a9a5f05e46978d608ec305243b04d998a76151a60fc559046d01c6038807305b52f460d28bd0897f059c0d28708897b12f425f872388e21cec391474d8406307c3a64d97884e33ca6cac6850d2235c26c9c233012d364602984271b1f11fc1d946b38d6606ea6c6c0591ad1362e0e181dc9b131bbc367821a9b0f05240a182da9b0b155411d8c010149360e6bb80a09b032fdc05b4d7f9ad235f60dd86c10d2d308e0228c229af7011c5ef4d7980f20b6a6bbc6851aeb1a446b4c43d1ad10ffe0ca83ff016535ce06980f29ae3019421c8d6897fb02cc5fe80a09adf15442c885709adb097405b4d6b86e61c226b4c19d0165359e02c80849acb31240504d638076028a6b0c13501091e36222878c9abf14445f54d5d8856093402680ae9ab71a9c3454d25884e34926acc43d034202da6abc0a3189331241d54d558ac6354e2b085dc9aa3034c0b98c569a9f0f0412985230b4d339e2ac81c319cd353627883aa9a971bc43a04d49873a109c20f4d478ab21bc263dc05318f534fe2138d3e9a8b157c6414d438a5e151266bc43d19ad350601281f49a7f147464f4d3d8a26311e114854c822b0f046238bfe821f045400b810e9a77321c6598c809a7300bc69bc6870d2534d626085dc9a67148c1e04d3186e21c22696cd2d014134be65980a09a5b1a2434080849a57321c3428691186d34a632185dc8f0f1a3434286730d221e1a693c42707c2147466d4d258a22336a691c69319620292690c51107e62faa68fc3df0769347621a83c09a3719a433386230cb134661ba862d0cb131062878c40986f10fc61b4d17880a104c2c14d1580a614446884d13980208da688c47f0771343e35c84029a1b157c2c14d0b9a0234262b185611a0f11dc23e85dc9a0b1c4c34780a09a07144c2c14cf3809211fc6794d01884e14442c14cff800a08da67ec691016533ee5fb823699f317e42424cf7838608da2ecc5d90a4133d629883c499e70fd41d94cf180de00aa24dc49b078d33be2aa81c30cea1ca2676c5550de1336666c83aa8ebf04342fd81eb05ee0aba355c6ab0ebd33ae32c866498eb073463a4ce98e861d4a673c25d046d33962918ce3890e0f0a670c44700ea094c05e4cdf839600aa23dc47b0bb9337629985a699a7143428f85dc99970bfc11d4cc781ba058a657c02f0141323e2aa869e990711146414c8d80b202ca63ac5070a5a13ba638c05919ad30de02c825d0169309e02c80b497cb111c03a80bc97bf08bc04b4bdd8c5a0dd418547978342315c00380b28f1f0f9c1e4478d8a620f223c4c0750df91e1e05a8009046d1dfe0178cca8ce300ec33847778c1a2f923bac42d198d1dce1ca8cd28ee31124657476f89c630da3b5c56719191d363028c708e9705cc61347498c0a2f72295c6050a5514a6302852887530e541d443ad872a0eb21d5c395075518463008610891b181c24646518c0619421e1c39707850ef61cb83bc87830e5c1e0429d850e0a72150c28705410efe1cb83be8e8b0d5c5ef47098522323a37ec44518e9036638480d88daf1c2436b42bd8efe0af233ac6fd0ce91aae37e86aa8d371bf434d46f18f121bc2008c78900211b1e3c486c68e771d1439d47478ed61d323a1c78f0edd19b63c7866c8e7f1e3c3c647278f1e) (ReplayFast.packedGroup 6 0x26ec0bc8c730d0a1a2c270819d0d221b0405b81bd04a60df41238ecc9da7032c5034ca380760a341438ca30e413b463968ea89d9f19cc70d4ecb81461a343668eca9beb0a34145803b1bea1c82601cc030b453b3611982829d1701447454ecb85160a1c01c81dc9947328c3444ec9872a312a637c04f18dd3b1e14682871d8b04d40784cdb87c2336a759c6731d653b0e02f8e4a9d8310b41ea8e749adb10cc3488d6c9d7f36a404b4ebd9bc6114a75dc03b0d0d3ae61e886de9d6f03f40154eb580ea36f2754c42f1bf11e2e33d878b0c7131561d08c549b4705b46d14e9d87e6322a6b9c16d1ae53a5e73c87749c3b10c42d68450993f0fbc28c8c9e9aff12641e34d1189320f1266fc0531a2132ee21383dd196b14441d84c0998120eaa656c6db1b8930661e98e1c919710f405948c7809602ba2d5c19d1afd16962d584130b49230e21580ae910303740b0486b873e01e466f4825813a0264404ccad196904162fe81051b4d1f5607f8e968e9308142c887488f230bbc3084337866e2092376c2f112790cde19b8eb5110110761778612866f027420e88c7066e0c4c60c886b062e3aa43ea43379d6a220419b886b0dda1c0c3be88c305d6184a376c35710110cde20e88c7066e209220ec8c30bc210744658cbb0f21107620e86ed10d60c4c18f8e9d0fa9232e20e88c30bc21bb443588558c3618e2404c855070110764658eb511020d74404841d10aa0e04381877d1d5a230a42ac2eb1185107641283130646107442a480990121784461480990123ad444082e71186232c75a888106ba027404c86110f0a1c1c1c08313064a06343ea4eb584fe2092759c68d01453ac61738dfd8bce37f2757c08104353ab62f086109d5717b414f4ea98696027404c818d0faa0c5c65a4ea785e63a962fb82ae9d471bdc1824c43988632ba19bc09d066e3062750cc590ca12d5e6088bfb047208d42008b569b0310fc6c08ce68d931b240ee4e9f85aa09ca74ec09d0132063215ec3e50f19018603080630579100e21c84028df305dc18180a706521be4345441d883a103404c82f503ca094415785fb0bee15fa618c5fd021230c274dc6470b093a6660986649d2f027404c818e8457011c151822b03e13a56151822d03e131c621e8c708497013412580ae9d1f017c1ea8e8f0ee93a4e17b82ac833301840cc80b299fb33f40424ca580263292748c4371ce93a3e34e80869d1b0bd41564e8b855207c2744c0750f19087610e81cb03e13a1e21784529d0b10bc2284e03885a380a700c4091c0114ae02483b685430b94150436185120d8437a44e589ca14aa49dc19d12753a0e224826d0b4d3a0622480750a6e0f2273fc4310b5a114a64bc09d09860c1c64b4c9f8842327a73ec43108a1353e289842b049a3432201c0650d221c546a780b482b7155418184030d5a1ae4339815b001a386a73dc17d014d39e635185709cef00d41eb83a899d300ec1d4455389ca154c67487489ceb017c1e04e738a261602738c4e30965119e07084669cdf2f8416d838d050539b632385808dcb1b9411d44758bd611d26bcc0771af139ae21483b29cd3024417d814c9ccf1e5c3424e65890e04bc256413d87ae016421986850d121a4434080b50166021c725811906ca0804176813c9cc7013c1dc4df79bee02123bbc147096512ae3bb84aa9cc3017c1e980849cbf086461986109c1b0a84373877b1c1939760b787209cb701d422383c699eb111467a4e598502153264bcc9702cd395e1eb844e9cab0f9c2a64e5380a2044401281f69b9f0d5c6e74e5188723872727c433089d075e00481d6927f05fc050493d8bca184249dc05919fa021a49cc0d3006e390c0ad493580ea1e3a499c933127e24e418a893c926724cc49d831d126924ce18c83231265393601a8cd91c970f5c01a80849c9310cc05a4e4792fe01644a9479797f61a4421e87969acb00ec6b24127824e00aa722c52d0b4d390e35c868b014d390662c860306ce38542e186ee9c7f10cc05b4dc38bce370a71ec6790f2538ee3be87669c731bdc3c54e378076314c1d44e35885a1142719c41b082238c630586090b4538be02c80869c5b01dc1e44e2b80a2042a338c3950ce138a662b8d589c4f333404b4e258886115a711c55108621a7a621c0591885388603283c09b6705b46d94e1f82de029263bcc77014d387603283be98bb317422946998d1a1a6405180010165386e2aa823a9c33017c1df4721807602821ffc13502da034c07986a10d222fec1ff46278daa1c822c3c5e30c1d16062c0840b0b0d18963128627083d385e05d81ae9c2b0d9c3284e13802600840fc4e1187a2113a707c39507ae19c2706c5e70c21382e2f582e906462c8a1c1c35d0705381e1ad83829bf70d24633430d82ba0c326f8c43308a237bc05a4ded8abe16126eac42308ad303e0d084bb1baa02ca33fc68919621c3c607867f0755370601c80a289072edc6f8848314d136d612080ae9a8f37043c849df86f61962241ce07085e2ed41e7848316fa017c01a89df0e161c4c38786910d061cbc042844f036632340608b0093bf00d41ca83ab075213c42f7805f13b6277c5dc82491a1a2eec6fd8d611672012c05780c1030237b45ae86930d2a351c38c84bd0a4a0f02241c3cf16fa120c0608b01006a0eac2798c0f00be382c6da8b9900be))) (q (ReplayFast.packedGroup 6 0x15342a584eb0a41097e08c836504be1dfa78cc03b1e313cf629885469e4313e42ba43c780ea0f1a6e9cf21032e374a79dc6030c0a1662715c2a91c551bce0e486f28573138c15c4efd9d8e280a618c5ad186133a601d83ab19d213c477e4f398b5a10c460f4f378876136279acb8f09f22dca5abc30316ad3cce14b81f29e6310d433f4f2f828e2f7a58dcf0d16350cc61b483310e11186622d86190e453cb61e98cc48ec301443b04f2b886a0ca2794c5230e9f10d473a467789fe19dc3a74f2782de390c7904f25874607340154f2382f22d2a2abc55709721a7a790c16f1b353c7e21784c98aa216b4051868d0d0a32c43b18e230e5a166426484529e3b17cc2904f1b8c26166e3ca865089670a8c17e43bf8862166a1decc5d01450ae625982b90a9901a62d6803b072a19c40518e3718c213dc279856b0d0a1a7c38a845d0972131c3a183bf077a1d4c03485289c3300ec0518e370d0a1a242348e189e3310b433f4f1785e60b6a75dc42f1e1d3a167428ebb0e593c560e581cd0a753c4e0518ed199623b42788c4f10a993c3e2708c609c6b378c71a4b639d6a2d8a786c43b06510aae24082ab02213c2e2d085468b3715442cd4e198d021c5470c478f888e1e3a784c4f915711d6e1d5875b0ae93c1e269869e9e0b3ad45d14f039d6a2d1a780c551086e1bc2729c085010e04bc10a8e52826316b40984eff84a61692732c17106060a1a70cce191cca3b0a77ec4691ca50096089802503f11d5e3ab8780926b111c49a4dd38376033c6e94c098c9619920adc4bb02b51b6636c8ef497bf011c1fe8bde828313e4604413189f230c206fc0df0055047e147829303ed036e3978ea881a301140a080db0219019e06880670262122c08f4efb8082170a77cc3fd18453bde0c181669d7f0ff475f415f8b7a1caa092c12502bd3bd62aa8cf6986315446184ce1832633824aec95d12c20f4c4fd495d87ae0f444ae4ec7888e3b1a779c5ad1d0d03e600680f89de30f4c53d4223844614cc2a541fb843e07ea777c0df02d13bb62998c1c89b3065c25d84d89a1f12ec6878da29dd703740c0810c9c5703740c18e2a9dd316b42a884f91cf1057e1b9815f0355241624f89049cf339e47434ee782fa06f24a3c55f128d3b960be817f16493b865c68b671b462d2a3a5c74b1dc23b8e0bc8b589dc31d2c58e41e383de078a6a0c0171a813b7e0be8b8c93ab06444ea818c9dbb2e9c4ed8bd89da7007c0b44ecb8812106c2c24ec78c16183403a83cc98c72df40bf8b26983f378c22849e38c160f324edc1c3183d1b8e21b8e18897f037425f8cc68b87318c75445bd885e0ca625d869e857304bc10a8088856f04d46b0800701e1089611289e2850f12ec0cb8158850b0a541488166846b0f4471a40b78076028c34680b7050a1bec33985c305720adc2de828905160a1c2b489db137605f41948ed7046a098c31a873f0dc50a1612382849d67138c22b4ea781ba060c02882a9022534d62618d349d0f13847434c5d89c210bc62e4285816e0a144c24e6f98ba0282651c01b005207c24f1c2a303e5275606e8168938f17ec157499d869e05741aa44138c16151a142cea7051a0a2c01d8395050a253c051868d0d0a19cc33589cf1dae2672142c413050a144c2c08631138e0a24143803b1dbe028434686730df63b5c19489e2938f144c2c0822904da11242af89b38b5226b632e8282850b104c01d8285135a05f40518ec70d1a3b4c4ea49ad85120a2c01d89e30ab2328a142c413072a09b41428bed00ae3b7c6fa42858abe3a0c299844904da16a4718837b03260a144d681a317c23b2a209cea7051a0a24145803b072a104c4a780a30d1a1a14339866b1dae08ec4cec05f138e153c4d989478a623a0a209ceb31cde0e544a38df500ae02f420284131d35251e142899d1dba130c70084c1128e3102737ceb30c8e0e3c14182210cca1824142819306f626b40d18e6e935b0a34144803b1dba02843428bfb02aa26b2759c25304da02ec7598ee10a9e106c4ce8289051600ec050868d0ce608f2759c289051600ec4e385591d6608f2770ce9b0076102450c899d01423b4c346499d9dba05ac0bc8cc713393b7e0be89da9dbb05bc4d64ecb98260a0a753c0b71d4d3b1e01d80a10d1a1bec14482871d960ca427886310b013a9e06189849c9b0aa40f94c0980823022607c43d181d36861f98da09b0309746c0493b887a24ea6fdc3d71c9924e60b989388ebf1d7c6fd4e7b80623b1a60cc439183139ae2f186109c4300bc73d43ff80620ffa70bc3771c2d340e1218d028de70e6c37944e9873613a206cc28d01b10876023821c9b5f10e471042a18bce0a826c7c0531b1d33260298dae986333241d5433d867a30c219fc33f1d4d398e0278e6a9bf710a47314c758bee37ea2b2c56518e93b6e2ac823a9cdb091c7364ed998c6114276bc559139d328e0518c010475318e63183aa816f02dc01d8395051a0a2c4b180591945377e12e8dde9dab08cc2898ecd87fa153205bcecd046602da769c5590ce6273a765c03b1d9502de4fe806f07d6308c05b4ecd80760e54146828b00ca328e33586850145273e144828b047524fe09081ae816f267476980b700de00ec146828b050e276c4dd893f02fe1a343448cb119461b34352872d01e23aa409783a71af607744e740b78866) (q (ReplayFast.packedGroup 6 0x1b5427f821909ce080411b413d827a0a744e1c069150104f652d8069027a29f452c84331e1d04f607280690076321c02c86850d121a4438783ab1ad2270c79a89c502792bb621e8cfc8eef1ddc7274a6580ae3be252fc5131c99296e0348b12949b18fc2ee4a3f999e36ba51bc4f11d9928c62918efe945f39442678dca93f33c441d549cd80de3be24e4cee5176d1c8e13387228eef137c1fe877680d301a44d5c67109e208cc766478d8d1a19cc3c68dc49337060c6634999871e19a24a7c03b1e9d25165ff878d84a6097a3b9c28f052607c23adc60b0a951c8e13582da8e2705e40be8a3e8da32ffc2c88dae80d319c42788068828305e45234069828208a415b80688c4f05f4534414180d2031415c803b0c4e155436884f90dbe070c36c875b0e221c4c0a08c0b0ce61a3c10082e11c36029c10d835f063e186c0b78ea30d9d1b4615c86270aaa01a401d8a3101461a1434886d10e4635c42258a5f1ea21e3402b8d688da328c412e86d08e471dcc53246d1946210fc3c34627857229322ffcbe10a99132e0bc8b3085730a7403442b787f2153214ec03b01461a2434083f91c6e11a433884f105710a661478f16838f028c658872d0d0a1a442198f61023f32340d98e4e80d301a42658a7a80d3132c034894f053a0a6401d80a3023e08a40e38a5b17ca2f3214cc03b00d2253c33880a30d121a0414e84cb023e08a40e38be50d4a1a34339868509e613dc71b8773072a16242a88aaf0d3e117414c8179026a34bc73d82b70112002402f805d05c208ec4fc82190c42189a14cce37072a00ec05186850aa21624557869f08ba1a2435286810d1a19cc33884f309ee13c43b98ed70aae0a644cc872285331c547268bb7179a3a443028298838f00ec051868d0ce619c427b84f11c6e1dcc1ca825304da17fc0e38b4d1b8a01440e0827503e917fe12980a30d1a08963398de11a5d071e2a8825301461a24340868d0ce61a146e28009038e3204042813b04321b44358843b0d3e12dc238411f845200ec051868b0d821a2435286811c6e11a433884f1032608942ff8bb7128a16244db841315da266c52d8f0300a2037408f8a2e933705f401d80a30d0a2fec34686730cfe162452d8b62928b00ec05186890d4a1a0434686730d0a38dc33884f309ee15544e78bd90ee600ec1ca8a0b053117fe1148a7e844b064c01d80a30d121c3c340868d0ce619c427984f709e238dc3b9839504a609941368225176e266c2aa89cf1b8a08e400481c706020214099877f0bfe25145e88a371a5e26624cdc17d01461a2435286810d0a2fec34686730aaa273c33f8b6b13560a62112c26d04ca094c051868d0ce61a1411f8e4d044a07cc2aa8dc5051e00246978b4d13362f4458d429d929e1dcc26589cd139200ec05186890d4a1a04342867109e613dc71b83950aaa2bc45d4829905392bc601d80a30ee6132c03485891e0a296e01d8f30853b15543b989cd139200ec05186890d4a1a04342867109e613dc71b8395175210ec34f8557096e171433d86790e6a11c40bc8135056e0a74044429982fa10ec34f8557096e1d0c33d86d10e6a11c409a8d2f056e022402e82990431254638a86848edb06ec3b680a0929f2e34265c03b1e26132c52d8a53085a25444a7803b1c6929363b98a4c94b73aec03484cb1d6a3a1452d44cb8076028c658872d1d52132a576c179026a0adc7ac81b894ff08fc12f4a37854a052467444cb899600ec0518f391e322e2a517c76117a126de0398eec936b05dc33f44cb8076028c658872d1d5201a401d8f390ee6132c1148f6d1c1d19fe1818e1b001a0552265ceb516f1097e1c7828280d300ec034825f146e295405186850d22132c6b88a72899701a412f8a3700761dcc530867109e215541148f3d14fd097e03484cb00b2321c3428691145e35a46438773007626d44db8b8904be19fa517c0691ee115ae726870d1a99132e01d8f5b045219c405184f10d0a1c547b78b091e52151a034c4cb0ad610cc6308a2f09c210cc01d8f5d129e25440348a52945f19c4278803b0ee63ce42198c61145e08a42708f3d14b528be2708a4c8ad7132c01d8f13145d132e01d839515da10cc02c8e0f190e3d7463086850d1e15ac34884cb0e512bb601d8f39014632c478c872d15da3aa45784aed8076028c658872d1c1e13c479c8aed04523cf47548af895db00ec0518cb10e5a1dcc7548aec9ee300ec7b78059190e19c434484f10d02021c10a8e549edf3d6c11486711edb13c472a4c098b8e17443048c089d0b16b47424f6b87c60f22112c23f04493da64fb83d312bd397e1778e5e9ecf0efc3b187311c39379627c875a8aef37942bb4f65847e0a0a6d3c5fb1b4d33f602c8cfc8b4b18242d24f638666059a33fc03b087219fa7b0cc871966359a12fc25f190d393611f8e4c9aaf13c46ab4f5f8c12199a7aec433183d097e21f80590d0a1a243488681016602d412f80849bcb00ec6f24f5b8ee62bf27acc17f01da0c5404280091b093d5e3978e1c9eab0dec3334f53888a14c47a18e2d1e822f827a8ca5f07ca29822b9c5510b5a15ca2b8c5510b5a15c253fca7f1e9f10fc7a6c25d0f0f1e1c0514f4b8506199c33483798c460de432c4f499a6a05a271ac0691c693d1e79f85f30a993d1628b85f703e53d0e298854a9e8309ac32b85a49e7f) (ReplayFast.packedGroup 6 0x3040e98ad703a6384406d81d3171a095c5a540db81b6074c0618237144629b211bc23703a6036c2e5c5cb0a322f122e5c3cf188d08de06d822903a608dc3938b3e846f37a45c681d3846e074c2c5c0c31455074e11b81d30b1631dc54d458b956208de0e980c3046e291c1e88b0d0b9508de01d83d1046e1a1c7014237964e08dc396872f19621c343408caf1cee03ac761423787a210dc11b8e5683a7074c06d858b0186288c51246d984521be22c5ca6103a6036c1ea858b14462b2c36c8a968b1708a4121851303e6104c147858b1591298655881d381b6074c5308a9c8b17090c2c54a9d8186288c5374a6187aa37a4530802f07aa37a45a78cb91681298611482430a2607cc209828f0b162d020e9c0db0186074c5288a2384521c9a0e9c1d3005e0f5479c8b928e4f146437cc3f30a99074e06d82430452144c73981f31a82104c700828f052e30fc14180bb0b1600bc3188e6d03222dec0b186f916a9036e06181d30e4e036c5978b7314c2095c55b40db81860f4454e8a23152a2a9c02f80da953b030c5ba8a6304ae2cc2393c1d3074a02dc54e872703a6030c5158041183d31de02f83d101b7036c6b04c1f87a23aa4043c05f07a21cb4395872f0e1a1c5434083ab1d8237fc0434a9d95621c9e0e9872707a210dc7874a5d87a2380c6588c8681b71a0406d472783a6172c1e8843718c208de26f872683a729740e98ba70186298c1ea805f046e2a545538135006202143408f571aa508de0178c7707aa017c11b458b9a162cb211bc3f3005e30f479c82151c6e2dda0e9ca5d046e074c54e8ab107aa00cc263c437072e028c60f868519621a3c38a872d1d821b8c227858b098e1ca254ec03318ee32e41ea805f07e6354c6b08087153a085471bc5110a99354e1f9867d0e2a3b042918adb0a22151265cc3d50aa216b470e8e971d1e1cac2788215196b1c54760852307e6152263bc3d500be028c6f48c3d1e721a1410a87151d82148c1f985490a222d3a0e9cb8d03a62b5a602c27901791d060cb8da309761d020e9cb4b14ba08dc09a8f230066017c21b83970b12029c34286890e2a1a043528d6101060f3c10a81d3019e0e741dd80c301361d6c2a6854b1972148c16a82c300e608341e1814d0056121c1d784ae846f297470882370b97030c52b4237846e030c51585cb120f144473645cb818605041dd85890322241c5238a6905360fcc28885cb1219241e1e78427077616242888b2d08ee11f42a685450442182c29d85db04fa354a2e5c2b5055a0bd42a385cb058614ea389c4e10b1908de0618a2b018608dc540803914ae16b42a88141014a31dc65886310e5a39fc26f8998846f10dc06181910e262a0401c85ad014e1a343ae857109e2307c1e78237120d19262138511165a11dc3244b2d884e0fcc65a4ab583863bd470d825305fe3b4c05e4a5d818638dc52e8b9d165a2dc46028ab49c6f38d405b8ac917060f546f48b409c6b030c5374c0587aa37a236cc05f1bd22b1c2d68d610d3a39f212bc3d31bd102de0608bc50db2384456b8bd7171a02dc08eca0b00be0f4c0208437072e16242ac81c31c6e028c34686850d1219cc38a869f0cd61a043878edd19d239d4371845d023a02141d5825b04ae1884292813b09f6301270cc0dd1ded383e0e185510eba1b34339857503ba0c7467444e9838a13a26b7c523042a152a36cce0f018a1b645d3423d801a08f236cc4371c220f4c36f870b0e2a39d436f87110eba13e46b786d89c23030c53d4e0f818a2f126dfc2ef0431355e0b580dd1995163625d819702de10ec79380a1001e1a1465887250b7a1cb426d858d1d0d317662e8c729a9b205c0ea882699fb00f40bd829b01e133ae12989da99d3070c76d4ccf85360772610cc21152e00f455a4c21807200dc5964c0182fe0a6c36480a68d471a8c2b846bb8d760552098c04102612ea602387728e831ad43a084da96d710ec6874b6387fa152a5a6c0411b7e276a365c19102c51a9e35386ca963b0bf415a85c90bee33aa58dcb3902ee2c7258bc16f16cd2c4609081aa961330044ed4af18ba23082527c75b19711c4e3898a4f147508ee57a817d160100961548051004905660aa8159001a100411d402587560ea4278846900490fee4d583fa938710b470843fb93860fec01d8af0856f08a415b4a4f8e2605fc5274a5b8506271616189c493f307cc6a08e011ec50fee52d823316120fec01d80a30d121c3c4fc4a37946e0eaa584c06917ae04f4584806917262c367688c7294b701a4540813d14b601640348b091a5e2e4a584c069169d04f64d5813d0076270c578cd5715e209f415b4af18846345c3b74a59884628fe220876e945f0fe473849c5858209ca4e1c09f0199253e6b48b8c8eef13c47364649848e16043248d528e4f10b470c423784fa153209ec13d046e032c393473989e2333a393c23300d200ec0518e370d0a1a2465884690e2a1c3c39683ab09e21ddc1fe8ef900de28fc5e744e78466273222fc6910e2a28ba14ec559129d08de09e80cb00d22c4411b82330076028c34286890e2a1c3c1d584f107fa3be42a4805700de148c1e08b0c846f10c42168b171b562c3209ec13d14b6270c034803b1ec238dc1ca8c870d0a01640e886890d0238bc38783ab05da17bc393866b08be1a3433980e508e20bb439387390e8e)))) (q (q (ReplayFast.packedGroup 6 0x48c0bc8c730d161b043428bfb0d1a1d8c09a855101e634bc005869f00ea111c1ef83c90a4615442c4815b0376064c05e825309a616720adc44707be0f1c2498075079214d4763815a81e7048c0bc8c730d121a9473d8031026a03ca15cc2db0a9a199417e85190a2a191415a42a39d8e304c13440f3874a036c1ec80f30e3909a668d866704d20dec5f240f3888e0f7c1e3849300ea0f2429a85231d8e31cc34586c10d121a943428bfb0d1a1d8c34781790aa216240ad81bb032602f4129859d0c06134c32787290736003c1cc80f301e217c43a1415b89be3b84504848b18260b0468d4123824616b406d80c302b60a8c5128c5d14810a8e21880c3072a085c5218a21088e01d401d8069079e0f2429184c8842f030c51585ad18b9056e09180db02b62efc06183d705722b420adc15b16822b240dac13500ea111c2d684310aa231cc0bc868d0d1632c43b186c10e5a114422983cf09be0f2429183bf0b32094c3268be5032606e41be866682b716b421880c307ae00d415c813108a21cb438683ab09e2056c10b8a9482b700d41eb85ad08621144396870d0e5e1a0409a8089042a3db41d5412381b62f340618a7b15ae048c0ad8313178a00bc79180a10d121c3c352868d0eba1a3c3428075088e030c15c83cf07922d2c2918e7b072a15445d384f91b9a11b42358a0b0876155c274878b0ae9056e0918bb7178a00bc79180a10d121a945a58ba7005e04d427c8cfd001a3002091c0c314f62b5c06d8bcd178a056c7918447047e08a406182b9079e0f1c5a58135054606240da88e311da048c6ce42a381860ae41e7813500ea111c1e48535078e3b1c2c48493047e0c4c11481d1071e097c1348d1b093e239c5048c2f09160a8c472415b818629ec06d815b179907b61e78f1082b7056c0f68191176e12f411481b515ae2edc01780a70d1a19cc2638684836b111c1e783c700ea064c05e827504f623dc4818081036a241447144c797f626d45b341ed83da056e56b80c30572056a0f6cbb7097a06442c48447079e0f1c11480c303da23dc04088e30246127c0a682c10722346a0f6c27500ea111c1e48535078e3b1c1cf822901362f940d2827f188e07b40f58d1b18f2127c17e8bd0897b3b940bd8a9889172f4416d82690179095e6098d1a844b13c410b415b976e030c5638b3f005e2724710815b026a34bc344868b04a6002400386a50d822f946c280f103260c540dc4217845239520adce2105721a341128b3e81b7030406d413382b62d6206dc0c3004a295c01280db156200bc1ea84c681b72e34012c0c1004a036c12b8217079e3844061858b026636445404133818604cc346875d086f15c42788084842f095c01280db0916030c2c58437042e2a0221bce1d0e5a32c4099c0a3014a00e4313813314c5095e01280c3086e095c245c0c3004a29ea21bc025018629bc0128e11086e3c3c012858a88c3144c2b0868703e911761e88068816f3c442b84025818202dc01283d503a700bc7894025804a036c10b80db016e074c01243018a3202120e9c08509e2156456d85ad1d2d0216029847f07e60eda012c0db004a02dc0e98ac9010a091c22e8b9f005e0f5402f80a3187a1a3410a867319d6097a042c0b707aa036c0128ac901ca2ec44f5808483a7074c564423982de2d820e9c02f07aa3ce45e440d9879e364205bc0db004a036405b81d3042f109c68a40b78b1207440288217047202dc22e8bb68473090c1dd83cf0452144c0fa8f150a91085e563851d084e337a06cc02501b6036410b8ad7005e156402f8437072e028c34686850ce61a7c25a8ba7038633a433582ff019e054c77b8b66842f2f14099c2290a32393206cc02501b62edc11c81d315ae2f5c0728e210d1a19cc76b8085079e00bc0298ba71c1e13c406c40859c421a2434086850e2a1a34339802f00be10dc1cb80b70dc60f0466280850386276c67486070a4e085c099866b04b60c0c230866c84732edc01281d115ae172c05b40d988fe0eda05bc55900be10dc0178e210d1a1a1434486730e2a1a044e78e75010a181429381330efe096c1808238804b030406c80db016e009401a83d3023b1ddc2e14025804a29741e98ab902622b6a012c45d047e009401a83d3023900961e9805f1c061c34012411d95b63874114856b0e5902de06c83a501b602dc061811d08bb08a452f4025855200d41d583a9004a13c4234816b1ca632cc390411d87a62b5c15c8bd681b3030406d8525023a297456083d301ca10dc1cb8ab912ee25cc06c8559006a12f206cc1c30ab200d41e9805f086e0e5c2e18ea909f613d4396872b0e1a1bc400887150aae39dc22e86e30b8a122c06c411d80be0e5c5db8ad71dbe37d408e8ba68a4b036c2928a5d01ca0eec30c857300a21624114851303ea07343434619848615ce2b98ada8a4b07441e980db01ca10dc1cb80c3176e2b5c15c8edf0a4912f61818ce90dba19cc38786ad1cee12f41d5452598961c846b286850bde1c5473a86e30a4a19da2b9c559006a0f4c21b83970b5a30c470e84f709e61cb4398872b18b61b6c3868f010ec61c542b98ed71cee3cec30c86e2961b1b6c67b4aa7806a307a54ec0c314c51dd602f87750d3a358225ec4fb09ea12f2530c3910cd11a1e0e58d9884af0f44537423788d2398a05bc0b7174d074e05b8b9c81b7) (q (ReplayFast.packedGroup 6 0xf94712416586ee0dc40b24677807634141d6466d87da11fc65b41cf8986073a327c179185a31ca0e3c24f038d187e01a83aa849706141254619832a372a303c1b11c0d13be2b084ee8c0732b434945db809a36d22e5c0591195167600589e68993015411484c88ae701d422383c88ad72fdc4ed45578866309a0f9c2430452144c0f9452787ce3d0a28ec4270a3914961f98d3e8a3b144468f44d99ca2133c227448d848e3402236c4271be5114e32c8662810f00d404341d3884e14442bf408f87aa1dd2005c1d3137a023c0058986815b11fc731400b801602b40b7846c886f0f441fd41619aee0292005c0ad001605844a6829380b235dc6434161801602b40b084370d0a1a446c68964801702b400586850526058421bc16b01490a4e6e089a5091a08fc64489a680171a446b48a13001610cc16482cd05220a544d781af02d212d464740ad92ea031c229897507b2147404c8293052a10dc0c081851aea015c032805912b6252c4b58955073e00ac027804d015a255c26c8952886f114c4ba84370a3b25d4229867d0d4214741ec816b135e25940c0818500b2267c4ee8d61026a00c41e783d713da398c645846913a20a6c07d451d818e25d227dc1c309d300f4667443788661a440ce80991b9632344d484371299114e4ba84530132065421984e90d2236c46e5896513fe10de021843689d319f427480c712c913a602c81351b660ffc72583cf08d2398c4f64453818e267c4b2819508663234348872b1d520f5c6e889ec82731cac73f408f937a074c09c808f08a625d2236ce670149114e4c3846d005a00ec01c89ed13a2090c229446d82de399c050408f827226f40e9808f01b306744c3408f92ea036404783d9935e058616482cd05220a5409ec1af02c1023e63986850d22039422582cb05920a4c14882950312064404e813d02d2105c20483d904e6261c21980b300ae00ac1238ecb06860a0c04780cc87b3091c0e3c6471bd904f616482cd035d036609e899f038e03644f641c787ae25941e881c709ce26a20e3c3d1013a0f644ff413d827a071c4b289ed1b2e267a229c293051e14740fc41c787f625d209ec453006a04f40e3897488a7261c02c897513da114c4cf413d92f604f44b6413983a626f4124846d09d2031c4b28569130e016409c8d6889d313a446184fb133e06044d744fb89d2230c16482cd0522053c0d3899f030e261c4ee8195060624a2274c04b133d11b623683cf1abe27b2236c9ed018e11b44b244db9aea1caa236c987018e013c04c839d18f2015c2158d6905960b340278099073a31e403d80570d2a1a046b08cc9133d04e601a83d7072a016434986950e1a1a0473b83ab1c9638bc23680e702721d3226cc5690bb6173c14781d1053613e4290893689930a4c1478ca8898f0f5c1fd44bd8d1a19cc673448d844e2ea20e9c1d3137911ae34286890e2a1a041f983c11ade3202229c053051e0a54017847f0222044c097816b1a59035e1eb8c2881ab12ec0cb84e1085e00bc2c68f2702de003c06b80d5195e1a143458cb117f61c9419486c10e5a0a1c26c84db0c3e06f475483570ca20f543cc873d09190afe13684490abe169a0e9c2bf03a603044ba41d38186074c4b242bf81862594270842f0136112c2eb82c9057e0b341e783d507ae27fc4f6839f1cb601d47448c790cb2286c029804f01e605344cf8975142604d46398179165a1a1434584990d82156447487ab1e0e06ea21bc293052a0e7c67843d9873e0a4c14a804519e10f1e16f83150ea21d121dfc917063a24421cdc5ed10a90e662f6861b0e061bfc37486f7053e0c14072814f03110c1e12788c2854f091c11485131ce60d240f942a38a26153210bc16f16c9056e6e0812397ea15c2079c0f30246036c56880c302b629d20afc16f042d03ce079812302be138473f872d18b610da0afc1230546030c515812305463bcc56485ad0e621d8c03a878f0a460efc1298be512ea1cb4386839507ae00d41d584f102be2a940d2844707ce0f1c2498ec70bfd057e2a8815e8547056c779872d1962030c051803b14dd09a61eb80688247036c5e681231c21085e5fd8f0d001e366a0e7c0dd060e3bda091c12315ad06d613a8be4824700bc0798123036a2c5c05086850e4a111c1ee80750792014c1cf809b18f214d422383c70926121c763858916ce304c13484df1e6d06d622383dd00ea0f2423f8053076e13ac1cf809b01ba073c0154123805e03cc2a881b5162e02840918684836b282403a84471d8e15a43c783e70a6a0f1c249848b0292085c24c81b4842f01d43c78535088e0f9c1e384930b120a8a091cb6717f6048c78641b580ea111c1e4853501ba0f1c2498ec70916304c3b0823105fa0a9c79f4123872a003c6cd8b5e81e7036c06180f30b5a048c0da8a4318ba289a0dac12301b603cc0ad8ad08247048c07980c3042e291a091c12301e62a6c0adc02f09c2378c73f4123824603cc0da813500ea111c2d684310aa20f7c1e4852309c239fc1cc87310e6605b43b186c3077e16641298be5032606fc1be844707be0f1c094864d1d8e16244ba8aa5034a2f840ad43998b5a39fc39887330d861d8c0dd8ce1077d03ce0618a7b169603cc56b42b98bf617720adc075088e0f7c1e4852f0a6a0f1c249848f0572127c15140f381e6036c5e640f38876) (ReplayFast.packedGroup 6 0x2e447940fd85020bdc14789c7055e171c60982110a8d038e17b80fd01c517463e182010f7507860f0833f04ca12a433182f7055e171c1478c13071617244e38be10a8e14cc32c41e183a2209409e81050fba078411487d883c31ee42e8812501fa20940d3809b0faa0bdc1478209129a07840e5841318251ee63ea85d104ca128425487dd03a2209409e810504521f6413d87b90412072c47947d5827a209409285d1028e099425084a901fa1f5447a80b9034d23d61fc80cd00e623ce48e88ee8fb31eec3e888f30bca0dac72f82030fb123ce3e187bb12da1f423eec5d1104a04f413284a90942248c48f87cf123a133449347cf827a049441282650fbe1f74250891f0952248c07e81cb041201cc0d384cf11e51f0648c88fb1242246a3dcc7cf0fba1ee44b687c0904b106c07f818a8fab176c13f8e93020602ba20dc09d04ca049417b828f0ba203f407f888102ce0db40d384170812106c26184a90faa304c5f0807306d225342a347d58b8e182415786631a06192a2e8c26505ee1f520f7c1cb03e904f614082f7134a17ec4e38513027a174430487bd0c96198a09ec2f7050226942fd82b101fa271c0f7827f104a05ac132812501260f9c09e82cf11ea02bc060840700f6078a09ec26505020bdc4d289c70bf60ac428c809307ce049413d80fd02d6255429e84f1104a0f3c097829912b630740608057027a24945db8bb516fa24145804925997a26a40b8892514ad26a65b28b5916c2292c4d3c0871d5126962a3841304fe20940b58265024a0bdc1b58093029a0fe41f38103134a02bc0608405080e102c1b4891d00f616a410484ed0a75269607e816b05ee0a3c40480cd1102059c5e8841706d11f561fe814c8f7b12a4132462f8c5e2ce45ae817315810996132882504fe09943ea87bc92f7080472f496d840225b24bbcab301b62ab24b5c43f0aa23d323acc759176d099613285fb0b8e0a3c2a6838b17c1099617b82af04521d6c1c582f7056203f463382af024a0a3c60981cb12d609940398209081e105c05e8167035525ae17b82b1028e0a3c4b58c1292e710746198dbe92d7319c17b82b1055e152c1b4840f080e1dbc2ed80cc92b70334404807302ce105c4a649558192031447a813d101124966fd8b82834f0db40d3491d8c120dbc14c436b86d6182c107829891af235c46c81e2834f04f40d348f586da2204404462f8c5e2a6c0ba8aa48c5f05fc58d40e3856217340714369841a18ba092c2f706d204944ad82ae8c5f084410443098c4e2942092c36906120bdc47a862f06162bc448e8023024924866df85e112d5247648e830905ee0da41858af10b920ac40fe85d117ba1c244aa8209051e07ec0e8810512422494453881111be25b62f28e5e92d730cc3074925905a178430787790f02316436a8dbf0ffa203463488129243198c14781fb03d612a42a6491d85ee0da41858af111ea18bc13281ae91eb256c63348f192f227840be89c08c5f25ac1b4862f198e305a317c411082e18ba477c8ef11e2247426a892491e31344267892091df23c447784cd11e925ae17b83690562256e2e4830a824b0da44aa81af024a01cc061802b00a205324aac1cb183525360f189c68413040c75b42078412081a11bc3cf046d252e6bb8c728c5f10243174061872a018249bc4110edd24be212876e925b0674576492b807634dc6b446ad80be04d427086ac8ceb00d46248c86822b019421c811489b310cc385870f0d221c5439784d91b9507960f28910840f081c015428d89f219da145c28b051a19d2287c09b08923032281cdb90ef5077e0ef8d550c86143c2c041df8b0616142878503149907660ef800503b124a60208de48f3717242e985208f330974497892b0b1e24b230dc61b0c2116d62c986510b6a1da43cd47558b2216d43b387550efa14a42dd8610849f061c127462f982e0c2c06e84c30c5d1d063868e088d7b05bc35e458d89c200ec2c641399c4604e235ec7970d0a397235cc06509b51a8e6a88bf918e118763518e7e8b2b017c3564061832a10cc069816d09c2368c3cb8d0f0e8238a435c86bd0c3a0d9c2ca8697037638546b4813700c21e6248bc4f902b51cf6205873c84e309c45f648c78986130466a424f8856093c463461b9c7616d2182c61b0c6e38e418245d58ba6175424b82d50a75244617a8ea48c7718ec2dc863c8ea30db40d7438385be1d441c141ad8bce06b46e1490580ca35a4348872b079e3aa226dc4db1d51240e6b48def1d0d1ace0bc8b388c0f065c359439b863a0e6a174c2e90c0d087e10f89b691ef0e5c79542ab80a20aaa3afc21f1dd9019e0cd80668a1706043af41cd8a160732476c0dd1b751bce0bc89bc838f10ac0e3455b8ab61bca474c2431ce5239e1778eac8aa7048470b44f789ee154a317c09d0c5d23962718e2491c71a4c6588dc09197138c5db47ab8ca6168a3c7c25d1c9104562d485a304a6148c08a477f89e2085479e46b39b4613840b681350d6514ae1f0806f045e146463f849b99b614ac202849a8eef04bc5ef4537809e14720e6c1cd0a6e13ba34ec5ad07ae09746f8445188a21a746b347758a4608543a6c3f30a951cf62b38da08e3b0f9c7a946f789e20f9c2a246e38dfa004c28e46ad885a0f546fb46a58a621a1c641468f88861dba343c2790a9519b6029866c86e3))) (q (ReplayFast.packedGroup 6 0x2942550c3230632212252ec2e714ba1c0c5288aa110e6086c61988e694a30b9c5284aa185ce0aec1018381152b0c644374a679112221452fc2ef11ce080c61c4a5d8efa1b4c473821b04062342528c35706320e02526c7ff0646200a2dac3670b69290e01e8c00923700d4730457b8ac6246a17dc2fb0af50a7e2f8829e9483091c74d42e385c62c8a48cc4411ed503f610680fc84df012c775421f84de087a1f8c3f1123114e6222853894530b0458e4a2182de374a1ccc31d073113de2a884f6943700c47624a1380723ce24ffcd4d0ff5227e4ff889e941706845ac431f8f7e0c7c40c47ed8fe60e9c3f64a0986f62c424ffc3a7116d03ae46083a7114503a6075884f01d21ea20b6c39d02d927ae2fd8520934700a400d85f31345279e1148ca293c32f744bf49dd8ade209a4edc407003609fc05749d18036009c08584a50225273e2fa8484939300a400d851303ed26f6304862318a926de40681d510b526d61ce8a6f13630e741cf8bc507aa2efa4d7c42d18bd26a634986b50db619fa4d2c01b0046364a359c4170d651b4634887150da1082e105853a934717dc0fb47418d261d0434a498f90960c7443148699b4a21ea3f3c81b063220ba3eec81b062a205a0d9c7e710d206cc3d14361902a1fec40b87e504021f7441683610f3d263640b897f90320c7441743618c020bbc47383610f0925f6432831510992596445885f062a21d209fc11b05e204fc308495b89c2255673f89539ada1caa4a6c25d1c7d24563eb8adc877f0efc18a8323122924f6387872f13851ace0138163066a05a22dcc93d0d6605f40bd8a9a89ff1dec39f86b10f021d1c2b786690c7a18d417983130b7e16e427f80e503a20ab20b9c0ed02e525063c18924927b318c558464b8c52192a49bc31706422502359c9370d662b0249bcc631551037e04e806b01bd24a606280da924f33fc05143398afa33020aec15d06e60ce20f2c34703c924961ac8380879b35e41e6407180e202f20b9c2e31d5503ae07780eb0f4105b658c8173155605b4550436182320d82107c60b041e0b6a491c35904020b9c6c4491f8abe168a48ec1210119246e31f857e9233012465b49058c1a12c247fc03911fb10cc75e48fb8072317a094c129092d23d6306860b078923ce22083e51ba905ce0b98ee2853f03bc14f457b82420dec5f845798af215ec20f48ef880e103c3b741ad85ca06b23d5c41907460e8420785170a7a1eac2ee48eb8c7e190c62a48e58bee0ac23ecc04b03021f62461c185048a31ba412c2011b7d1f7607f8e928f331ac439f879908dd1f6612488c28faf09746db45678aa210cc12e8787000a00042b38dc48fab01bc1f580968ad709742b58e488f9f00d466c8e2e8f9716a43158d068a7301e429c83c88f8738942988d108f271084347478f9b3e044239dc0590e561a443c74473864e03bc2f5445b88b603b423945b98b72170423846eb868a2f8a33cc15d025702ec0d441278256049a19cc339195517ae2f5829f0dd619e439d879308e21e662e086388edb10cc2188a928e5301ec26489ec8de70f4c1fd46a387a639d2264c6fd0192132220ac4150d0913264ba86fd052a26f44b2803b014603143428987082b1a446c644118aa210fc39443ff842a15321f7c1c309f2155436f892918161c4418e8ece87b30974164c0390f0d01ee03d829581961bf206cc1a10f3101ee1ff86fd00f6036426487c3131e031472383ff018a25fc3798d831361036633686fc80f7259437e80c507fe108416482cd05220a540d7807b12fa19b44c686a3134624dc0b4407b87fe1bf406283d900f603621ecc16b02de0f6203dc6fd07de108426f8457082a0e7406282cb059a110403d8c7900a60a5414882c907fe06bc2088169130e267c35189ae81b300e406c81350cda267a06cc0d90ed91f0e017803912a51b76251866887ff002c4ba80c9141108de6d9823707fd054e06981c319de054c33786930dba02cc0a88e1a8f8301944954423884623923dec02f014632cc79646fd801628222b3cbf71c91118e37e801307be33d4205856707660ed42318cd482a71b6c0e18ced0022054c70d47b980b237ea350c03b18a60eb2276c3a1073a1212250c9c1143e00945014451873a101c2c285208837239c1778c38881b179430742179716085c5684405979a036c5ec4207840e2b221dcc27715910db63a58aa5153605b4558436b94522b5c1eb8ac886d31a44350433795b63c245644277968205e45c1426587a601a2039c38f00e508e62198450841315345f88544840f08e45c141e1884e0ee20e5c7d7066e00aa0d3c7cb0f9a00aa09ec5931c290496177893c820b2edc53383d5175d040e5c184e11789038e5dc8b9302e22db205ccbb1170605c45b0407383c2106c0718407081a0bdc039894d01720414749810306d2081c2a341058172078420d80e300e6101c20681cb020902e613284a10f7a0494412841b01c602e40d3813d11e5041617b820900563a4c023814c81fb13b41f3853a8173078420d8073080a02e404680bc81730784203840d05ee106c0718073129a09dc1b58546811b0db40d5407384ca12843de8125104a106c0718073034e0234082813d050203f40e882f7029a0f9c03d81fd0f9e23bc32e87c10bca397c47f88fd099e23aa039c13d104a099425087bd00e6) (q (ReplayFast.packedGroup 6 0x18241ae840707460e84207845705960ba445b864501d6227c2268bb7062a2f744be42e9881e101c22b812b07420e7c166854d092e002c1ae839f13ee0f4c4af809109610b2e304862305be04ac1ae8857074e213c26488b68543182431182df05960a8432e884a85bf0e8c1d088608597197444442a182560d7415088b70cba21a2150c35d02560e8c1cf82cb0b9e196c32e8dc310fe221c43488830f021dec22684ed0ed21b9c2a280e50a760a842c484f90b5d04ae09584c90fd504ae20b83a3073a0e8420e82970b6e197c2ea831307020e1c44488df114a0b7c2fc8c2510e60d3c1a88357015212943d98399090a0ba44928e190fea04ac421438787021754189841d073a0e840d6838701ca33e44534387883a16dc32f85d506260e041c382e51b861e1438389251b861dec39f8c2f03a20e8c1ce839f16aa14842fc883b17d21a1a1c3c3a3073a222c43d85f91b8630bc3bd81d10e7e2d5429043818baa0c4c20e85b70cbe17c438283811112370c0d6877b01de1cfc42a87c910c60cd440d4381883a16dc32f85d50e0a17c418982df070223646e1877b0dce1cfc14f87db10aa21c419a882a8703107416f85b70cbe1754382831309be0e046fe87831b8630bc0d6835b0ef61e1407680ef0e7e1c1c31d83870ada06ec58686be87030b7c2f883130bd61ecc1c087030e021ba439f829f0fbe2154439833510590e06492838110860d6c2a987f48bd70b7c07685ea8e0b0c4c46f840d035a1e1407680ef0e0e1ed43f082e511160c4c14b8dfd0e8a0d6c43a87f7066a267450445d586ba10742db865f0e0a222c2ea831517ba21d2382c65f052e2a842eac39f11960f445da45b78cd216dc13f88228b6f16dc334827f105516de1ae844d0cd20e3c334840f080e115c20e8bb704fe278220ec41d0b6e09fc40b45b7883a197c30482b90ca60e3c17985fb073e0abc6e381e91852293c2ea82d500e612c220ec41d0c120d7438288bd10960ae4316865310c6250461487e70b6d25061cf8940917b107438288bd0c120e7c15c8653155225064a08dc69553182415c862d06ba30a42db83191031250616182f5149d22f620e8705102e2a8413e88bc8e0b1074382884b062622f413e8816917b21741d1839f0a962fa43c188328e0b0c4c1ae8419080e16dc61645038bc20bac28186108b6f0e8c1cf8be90b6e221c46c8783108116de30482b90ca6082c1cf83a317d218b42db8837108620d43fe8aa911cd16de1cf83a30c120ae4329853b03fa082c32a862d073a16dc44488030bc2239c177841b12421e041eb81d10ed22ce22dbc78310e6203c1738a510e061c1441686d30ed22dcc10d856907ae16da3c1c5e105d62504308441d8c120e8c1cf88df10be0ae445e888b0ca60bac613831318622fa41058845102224943c1841c986310642038c2d985229045b94c27984e30a46e382f50a9530a62fd8419074611440f4854a984f182415c865307460e7c5f4853b04160b0c6e38282917b0bcc45e83131b8e20ba45ec8db06ba101c207865f117a115c226838f176d307e2fc84ec92fb219c1d3886c8fd717cc4de44ab87420e7c255435d92fa0d7433387eb12fa0d7433447eb899225f443c835d11323d7c1d183a1137a19142fb884d0fd6370c3c287070e8930761d1839f0b12163c5f3889492fb09fc40e47eb97ba21921aec35d0c2709f440e435d9132153444b880506ba21e4330865f11362274473877918b231a413d883886bb201417784c91836226c32d889d06ba184c3c2870707021d6c47587eb109a2dcc40e47eb862617cc18a8865103a15f432541a78052006c0118027094a1e9c0db81b1034e1fac084815d12f9306e1be82ef074600a400d83a10046009c31888e7163619943bd87850dce1c1c52888650c5a309415c85f9109a223c1918eb1053e0d6c40e81a70fd60cd41864c17982e2292529ca5307a2295260bc899074e2312606c7a7074e1eb2605c2eb062a37f2430c28f0bee1772428c861099a214243bc87110ee04f441a4bf997f2216a600c5f7137a199a5fcc86107460e7c09e8651106616242c78be710b11bfe18a8745176e2ee437f85ad1d4120861ae835710ed1f9641887e509aa20825fbc96d1029233609484ac8213042427648ad919a1fcc26a88ac955b0e8c1d08645155a17725fac01b004e1f44086862e97e31e143094ba98036009c65f4aad882e009c3148167101122ee2fa84ec916f17d44de45978b2e2ab446e45978b26165c4674853916e22ec42985e3162d2dee177820318692dce0f589ea8397072c3f04b5d8832101c2bf8dc70b092d562b4863a967316dc30d85690b122bb2597c2031b7d0cb620c8417080e0e8c1d0840f004e059c64b832d16361772591c5e7162d293646d885b0646221a4c7ca4d102125964c78964963b20442b7880c839700a400d8023004e072c2b787da93d70e8c1ce89ea85730e8c1d0828f05710c161ab830495432f744c7caa1131d2c6e3048664963306a4096420b87460e7c1054b1785ca3832588c8e1099a22ea178c2f10c212bc62f685e110b91df62cb8e14870b0bac1c287030efa18442f085e3119104a61d0839f0251277641789dd10552bb63cd8658916b0e8c1ce85df0bd2178429088c4831705340c581211ddd133e26788b4955b164446a483f8b1e20fa554c7850e0e) (ReplayFast.packedGroup 6 0x38c1a385f7094612a400d810d056a101c2ed8417004e057404780d701c60d1c2fb84a30952006c08682b1058e0b7c314816703ca0ad414781d1155a2fd43ef87bb04ea17942e88e5e82bb023c071828f0dd602a40ae82c7054a0bea0aec0d7011e038c054834703ca17dc14784df04a20f3c20c84170746103c1cf8dc7082623ac32589d504ea16a42a3853b05aa0b3c55781af02ba31844bb8add01e62b6a0aec39f080900964bb8ad9004a2b3a071c0d7011e038c01384a90036128c0868407015e17dc20b815d05620b1c16f862902ce18bc3df415d811e009c07180d70952006c251810d02ba101c057828f079e105c1d183a1066619140b381ab09e20db46b28978835700a400d822903e905762fb828f07460e8415a82b3058e1912071c08f0692038c3308c09051e035c128849d03560a0c0ae89eb0f561f941bb80bb194e09ca0d5c229122105761d1802900360e7c2a3828303ea2f9c1368ea51bb21f92071c28f0832101c4758583058e144c4e3408f81ae12a400d802701c6128c088835d01ae0e7c19386610952006c251849d01c6137c12883cf0832101c1d180290742103c0d585410a86168c0fc8583155e132404786450906133c0ae88ad036e13e45318ba7174a021c72b41b7873e2f5c540844f010e2f4a047c41904a2103c2d18027003604441cf8969142e26844e08a0d1406287c2d6808e83570e7406b83cf074606ac65181b709e217cc290863f0dfa31544e980411382170c50641b7994627fc5cc82831a62133a0d5c3a307420d2c3238ca3083a104c4ff830b0c89038e06b84a90cc206ac071862909461f443e287c90f3a17c41cc82e30dce1dec6e187de81c706ac31482850cc2137c12880d7079e1064203801b081e009c1cf810b094603a4320863f169606dc31780af0182031c13a80e306d6120c2d485ad02e22c7a0dbc0e911ba216c44383810f62228c2f881b7070506ae06b801b004e06ac254810b09460b4c074800b132d0b4e013801b02161f443e2879d001603b44cb41ab850a198412880d70832103c0d58e310b52168c2a08023004e12a424e82fd0e4609b458c41ab85a60a14330825101ae101c1d183a1073e0ba416a82d7059e1914193849d03560d6c18b848285d30e8c1cf853b05a6198406b84a3061e09f4174430f8a8e0c3c2f983a3073a191c1a6852104ea3d92187c33905d3133c17442d3850a0a441d183a106220c3c1698644850b105c142802707460e841b986451ad50dce20b802702c6059c1b982d9035e103c20c8e31073e1282268c3fd01990e1e254811086d70e7c57a8e4f1716021c52b4251870e0944304862305be035c1b58095080e0e7c1408bdd0906133e3ee881886d709441cf83a306d6182431182df194610742a384b197d226b220ec3a3073a3c72128c36b0c12188c1c3841d015209f42648c551346094220ec3870cba182431182df01ae0ff418dc407073e2f7424183171096218c18d87c8862f0e643e2831710910e6619083150f8d0e1e30483a3074213243224381926e221a1b5c609099223aa1b3c9b711810d761a58be2864f0ff406b430b8016272a17dc3a3074223ac3228250859b222c42583270f910aee65e8bb68543203c40887ff100e1eec498847281af132420382fb08320aec2c288eb05a60b3431f875b0616035c14082c705b20a841ae8417073e340c11989c712ba031406488f1035e27543e487c50fbe1f1c4108c0a8577132417d82a101ae0e8c1d0839f06d60e041b385fb13d61d6c2a581d10bba18541c3828317ce162441682ef17e21b5c41882ef1b7e0aec78d438785420e041b385fb09920e8c1d080d706d61d6c2ee861513d607442a5835d0832006c011840f004e0e7c13d85a90a760b540fe8073012e25cc46b88e110861ecc2c985b501020f4453c438181ae0a841b582fb0ff50dae1d1839d050219942f982290a410d9e1cf83a3042a0a841ce82fb0052006c0f8854b01ae103c20c8f470cca09ec2d4853b03fa0e2c166879b0616198c29085df06ba138c4168c3b07ae26345db42fb854213c406b835d07460e741d08023073e0bec2f9857d0a42079c13f866704820d9c23484850d42138c611836a86cf0a8417d85f307460e742be80d704fe0e7c29081e70a96103c20c82750b5214ec0fe875b074213242ee86290c2a07445b982cd0433199c271821910261ff440088030ffe20341b386fe84330864444887b12da20da10cc82105ce086436786d318b21c0c43b874517f10d6e43e888d09aa1fa217dc0d704fe1992166c0d7059a0e3c33242e9903e20b440b87bf01de06b2166c2a107460e74014801b073e17cc3238521059608a411f825f0992152c3ad8e950e462f9a165c3a307420b3416c86448543035c20c840f0a9a03ac13c85a8841708cc611412b825622fc26787f8825704ac3f884cd0fdd04ae26884d5115503ae2a6820b0a89035e1c0812b05d2305c1ae80eb054218241d183a10a9a1514105858901ae1fb432f865310d20bac1ad84c9070a17740d885df05f6186c048844b05950bee60687a881af0e042718129025615142a682e906ba0e7c257809105f6035c7b442e985d20e06150866902563962174c4e3094a2694165c12b0832101c150857f06ba0e7c2a6827d13ba0b2c1e983d114f90b2e53b83d7179d0a8632d82a10256))))) (q (q (q (ReplayFast.packedGroup 6 0x199a0d8c407081e06c422b89a5036d075609486688397194c33141b189c606c40db840708320e741d084850bea17e42bf80251792006c0118097073a0e8424285f50bf209f44ee41b7804a26d20d8c025073a138c5e28025073a0f54537802304150576012839d0742008c1cf85c713ca023c242815d120a138c4f483d5041625620aec39d0742171c242808f073e00944f28407081e12940a38457024b25641ea89e881af18e471e8eaa812b07dc1b38b9a811f225c0128419073a103c30586091c62225444e858f13e901fe012839d0b39009603f8025012a035a012c0d7011e0494012866881b3234c2c88844804b01fc2a083cf080e1064012808f0afe103c1cf84df08aa09f413c89dd0b4e057203fc025011e04941d1839f01ae19a4332854709522fa403f8883119223143d6880b107a0d642f0878304020e1461d8313064a0c640d880d9039621b40db87f280ff0e7c1d1808f024a1994012854717d201fc2f481d5163a13e42b7884112f623620eac02501ae023c20384190afe03641fe8a80823710b44e18de7078103661cf808f004a101c20c857f17a6023c092866901ae036426f83cf080e1064012857f17ae10b4043844e80ff0e7c1d1808f024a1994012854717d2148c06b8669093a12a41e78407083215fc1c9888b1022237c3da88b3108a0b9c3008e6b0bc6046c1ac82010ef2397c61d86ef008213e403f8a0505161c6c68e41cb804a023c0e541b78c5a0c32012c025011e049436e80d6804b101c207876f011e049458d83a30742035c2a1853d0cd21994254849d128600942fd82b9184a18540db81d503f2222440787b3116221cc46882e702360a245288357040630520fccb730ad2035c2a1812503f2200c40083190a0507e62f08b730ad21e443bd873f0c6907564a1808f024a222c45387b51022237c45988d310ea0bac2f282f10236080c1448dce836f023c09280d70cca00941d183a10bf6309429e8543083211440e8882d103e10343c087850daa1c1c0db8811165e234a0dbc81b103229443fd412d901a2cbc4674025811e035c09286690cca12a429e854305fa00940968bdc8353106420785a71a3104b61ba862d011e035c24e81251636106420786590b4e04b433c827506a904b614880d70952008c013812d0e450096013808f01ae049433484a90036044429e83cf09e21064207839f036e06a40ea8bb7069e0d440b580a91aca2b3c11f8275156e169c56c80250fae2a320eac1b7011e049406b866909be14f41e784f10832103c1cf81d5069e0d440b580a91aca08fc13a85a703f22b7c55d8ad312522d3412e8a9083f30e7c30e8abd15aa24f436f41d5811e049433484df079e2c6c2788bb903f21cb438683ab03aa00fc4c887ab0c3a2cea0fcc42f089d07561d586df007e2caa0d4c1b7004e023c06b81250cd212a400d811109be19942a183cf163613c41d0839f139206a45db800b1882194c557844f0e5a1c341d5803f00822caa0dbc125011e25920d4c419080e2902092c1b7024a023c20c84070cc606a419e81d50afe09fc4ee81f883ab049406b81a9067a023c13f85f908320e8c014801b08a2150c0f841a9824a06dc06b84a7011e075433184070746006c1d0840f004e0e7c12885f9183e30940858ba904e6371c18f876f035109ce20c83a306760aa42284251836e023c20381d50cc610642bf8251071e2ee41398bef04fe0c7a139c417004e2f740b34251811e09fc4ee41f9850209ec12f8bb917ba26320eac27f011e20ba0dbc1250946035a0d9c1d5164504ce3e880e90f3a03b43e2412986822f8a092c129011e101c207828104f609fc09581330cbe0e3c3b780d7080e0e7c09281a987fa120a092cbdd011e263409289eb03a220b440f8bf70ff50496047882f00522f7418f801b03ea22d4466801b005207d44c6897f06c221c4433886d10e6200427f8124826709fc014828101ae04a4047840700360e7c17c8093071e2f744778483131a01cc0a182ad1b4e07d2094c1330252023c06b84a904f609fc0d481ab93ba20b429e882f102a06cc418881f0f3e185c0d5813c8367237445187b1119e185c3be81ab8f2a1bb20d4c0d70832103c2d48bdb03520ff422a839f019a036c5e941a981ae115420c840f0b520f3c26f839f018e057655781b68267023c095c419080e09fc2c24129811e198a084c7df0f921f1418b8c2e811f023c06cc3f901ad023e04782510cce0a0420c827f04a213240ae816b011e035c1e7840701b2160c47584f11aca28344e082d90c1a04ac2e18751006a0304061894881b3106413f827b0662103c12885a902ba0d0c1be816b011e035c1e78631080e0e8c1ce839f021203040638483155e04a427885f30a4214f4651829718ea30fc0c081a9026603640d9830316cd03660d48419081e16a457a8b5901b22e42099c39303562a04099839f14721ae453a41ab806a0eac38886fb065504a620c840f04f616a41d183a1073e151c29d82d5092e1d440954109881e094413d839104fe057404780230356030c05e8129021212b40fc812118ea05344f380e5083a27fc4298b2310a107e658888b08213035c0ae816b079e11a42fa81091d92279c20e89ff157106ae26880d682bb023c1288417004e199c4ed827f071e35ac40487be81c7192c18b835a811f009c0ae808f01ae) (q (ReplayFast.packedGroup 6 0x20ac5b9885b05ca370c3bd86e700fe107429088db0bf2228c05c8173035a0a7c3d880e50fb612a40ea40b984fe293203fc5230ad2040401188d910562dcc03f885b1b861e0436a81d1025901fe2a1808e804704040478543020215a403f841d03a2023c011827b04ea20b43fd80eb04061fac6df86670dae128c2548785103e1bb43cf4023820215a403f841d03a217cc291802508320e7420785a700462dcc13f823f0482045c05c87ff10061ff46e18c2f0b2208143bc831506422b343578d85039214a208bc4190a46103c2d38025073a222442e88430b2204145d989f318aa0c5431488728173080c6df86cf0dae1abc3c28dc30f2220cc2dd85910a51008e01480230a46084c080856900fe10740e8882d0ff603ac40a828305de080c3f58591104a0e2c1c88831020a1b3c16d81171c8101fe047807f08961154334827b04fe20b43fd881505de080c3aa407f8c0a148c0128419073a00a4011840f00fe02e433186690c120e3c13d827f0b4e084c416882f0ff6205460988e705de080c2c88bdd022e1de44f8881906be1bba05cc1010ad2148c04784a9024a01f425180b904f609d440d882d105e1fec3cf881f11ce080c3bd89210dce074470589eb102d02e604784a3095215a420c840f0b4e02e40d5865f050502e6047839f094612a4203801b004e2dcc13f81110cca346409e848317c602e209ec39d0046103c11f82450f3603344ef80bc824b04042b48523024a2dcc13a827f0cca06a409e880f1022263c40187830ff904f6291813d11be217c2f38b7a827b29745334125905a20bc52f87fa82430ff404741018242148c080882a8243148c2a3827d04f220b441388150b0e1d5c3a44109880e103c3b7807e820b009420c839d081e38c44fa410184fa151a07fc025073a2f22077c419080e160a075c3a3073a006c2e787730a41038e0128647073a275c4ec88ea812300941ce8ac8811f023c09f802501de024424f80e3073a269453740e3804a26c2048c025027e023c04889b481730c5c166409181c6040425783a3073e02442a58be90172097c05c839f0746038c08084af0122152c5f4814700fa03bc012865b073a03fc35980c70772062407587ba81ff038c08084af028a0dec06181ae81730e7c1d180e3020212bc048854b17d200947668147028a01f4077865f0cb6105c1ce80271b4e0a0c5f182a101d60ee405c80bf02ce058c1ba81ae81d71f843ef85d10835038e08084af01c602443ad8101095e038c0a3814b012204f409f807f01de0e8c1d088eb0c8a153447280250cc2105c1ce80270be6107432581d119460d740b380b90211038e09e8101095e04fc03f80ef011e0e8c1d080e30292050c07581250c8a17cc0928c550c2a0094475841d02920e7c1ce8661082e009c082864b01fe27440b38dc701721efa07fc1d102860524011840f01fe133c09081e70152154c066818d091607f410c4125804a0e741cf812513c9048620b84cf01522752075c13f00fe106420780eb041209ac2d440e3827e04f408084af00fe105c0d980e3058a0b44090815d0e12062a0aec025082e0e74013816301720572071c08f073e0e7409f802501de01fc08084af027a06cc0828661083200a400d840f029a39a416382c305ee15344758a4f083a17cc2d481f10aa60d7407141b387460e8432282cb034f0b1c0a6413d827e023c09e81b682bb1edc3e984d50fc504f608084af028e0094332839d018e09fc1c7819107721efa08ac5971082165c41f884681df0404255408f8202223c44c85e5112e03bc047813f0c1e01fc3bc8c5518b2185408a89bd0c522274432813d06c620e460e8650822b225c0128419080e0e7444d81150afe224c2b78bc8822b226c07783a3073a0454290881d03a2040444788990bca079c0f58805109a0bbc60d8473162e21e43e680e502510456077808f027e01fc62a86150202223c44c85e50c1e1dec39f85690c6903be44c85df0c1e1dec358808f0202223c01280ef01ca045423a889a822b039444c85c90be60b7c449884d0366184c40240ef81de17cc309854c81df1dec3588101111e009444d84750f021d1c080888f022a0c4c0ae884d01de1f345f1881c82bb226c2ef8897004a17ec449856f0a020744746854c822b0094080889b0ef6177c3cc888e8203009420c8407073a040444b81150bbe17d42fc85fd0902226c44c857f1126213417286110ade1e043bd8b430e8e1cfc28084fd053616fc31b4115827e01fc0ae811518a904fe203840f1d6504560fb8101112e0574012839d0742103c2eb8615022a126427184a5113222445c18485178a1e9c07281a711361784178813f0ef6017c39f86350b5a136c0fc8bca834f00941d1839d074219843228879034e2ec208ac5d703ee040444b815d004a1064203839d081e115c5e281cb11d622dc5e485ad179604540fcc76b04da2c120e5c025073a072c5e585ad03622f220fbc025073a0e7c5df41b1825619a2080c025073e0e745df8407081e06c42528457004a0e740fc859d0a9a17e42a58407081e129422b839f02ba0e8c1ce83a118aa07dc5278be705aa0b0c1678d1b0202051c242410198aa105c1d183a10046103c013814d0202082c05e891d039e059c25f8c250cc5082e4ed80cc83f3101c20781b1094a115c04881b683ef103c329876b04f6) (ReplayFast.packedGroup 6 0x117455840bb96ea00445c5807d089602ec5ca80db019902ee06680b3817623a2008cb83171603ec5ba80c1172600d421683d5137626fc57a85550166395c120822901822bd401a804d00be0f541cb84d9181e0eac1d48b5909e2117c23481f50a8e19f40e0852312363b04097871704de00440738b2681f72dd4026842b0492340c1148d4f08c102e669d8775017103e66588c87156103d60e185550dca3bd2077c1f5054603f42a340ed85360ad448640eb8036013c39e8429013209b4224841f0852013c6d0862b0b5103a631f8d2881670164219872b0e5e1a4434080b5016638bc6b3825904aa046439b40e38896036606d8b8a817711242af826d048608a44d940a980360374029802a812716841bc4091813a130c64e408f853603e4274407f806a0eb2014c0fb000603d2013c2f503d2271a012c01b041a0844015402382de348c30c401b811e1064203801b0052008c29e857e804700a4013866900462344013888505d600a446985e1003615a420c84070afe2c6c33286110ef61cfc01282b90c2a18b454a8636804b008c4688027110a0bac012802911a6178404784a90f5e127445786110ef61ac442c845b09462282014c0270036008c0718029110a01fc147829110b20c54437407f804600a403f88b90036190c47589bd0c1a235426688ae80ff006c012808f073a11542ce89ef11d500a6014801a804f006c013807f0053182c014407f804e197400d827b022a042408288ea8053042447540278256006e011808f004e006c2a088288037009c011808f003614f4414401b804e006c4ee80fe8037009c20985470122006c01481f5011e0e8c1d0839f01260a3c16f85f7067e191430a8629055e01fc16182f7094614ec3cf881f105a20c440d85890dda20842cd4093804e006c01481f5004a0e744ff8b9e81230e8c1cf84b0804f23bc011808f079e00941ce839f0126009c0908091178229c4760805f0e2e1c6c6588683190e2b2c05480e9168635845c240918242009c048802303ee02e4012839d14dd02e6760809592a2321a048c39d073e023c09080270126008c0128419081e024456280a9012a16b45e1827504fe091418d85a8812b023c012839d0052006c1cf88cf0a8214f404a4091873a023c090802700460f3c01280910e561c547608daf144a03045194091804e10b4047812101260f3c22784df012202a4047827f048a0c6c3334027804600941ce8027158e048405c40278126008c09080a9004a0e745c0839f177a023c1e7801b004e29b402f80bb0e361a0c6b080e5167d02ee1ce8025073e2ef404783cf0e9d02e6012839d017229b2049c093073e00941ce8bbd0046023c1e7801b004e0484536805f01722b1c05480bb1cea1c6c34180d900fe12a42518b81021a358459f40d98152276a05dc39f004a0e7421a8bbc81730e7c012839d177a023c1e78c870d0a1c543a740938046023c049827f00fe137c1fe81f7011e0f3c012839d085a113c39587151d820f04512800118bd024e049808f079e00941ce839f018e03045358b7f1606016426d40938046023c1e78025073a10b4090827f018201fc26f844f0e561c547608daf146501fe1478c010cd1008e07580930832101c2c2809300fe106420383a3074215fc2fd81eb01da0ae430a80b916ba0bcc3328c250176236c44388710632008a05dc08f0126009403f80b916ba0bcc3348455080e10642bf81eb01da0ae43328653073e2abc26f8615079e0e7408080bb176e2e5c07780a911f62afa05dc07f080e1064049857f03d603b415c802501722d7417986650ca60e8c2fd83a1184a0e7420b8027022e05a46ec80bb1796148c2c880d9106a0c6441b4117812601fc05c8b5d05e60e8c20384190afe17ec1d08665184a040408b80a90319045e3e487c706321f82080c07f080e1064049857f03d602e45ae82f30bf6023c33482f7056a006c013816b0946043205cc07f080e1064049857f03d603b415c8615011e17ec14780250036009c189833b068a0c1c1968669095203bc05c810d02d9008e049802311b2236c281888681df024c01187df0f92140c3f040ed880e10642bf85fb058e2c6c5ae82731855024e03f828f0a4603ac32388eb058e3a9428980ef03ca151a03fc0eb012601fc0768523004a10641ce840f0c86042447589bd1c6227d47af827b022903b6047801b004e128c1c3407f81d6024c047801b004e03b403f811081db06c405cc4a3011d024e07580b9011e0f3c0128419080e0e741d0839f0126264c4ca8b3d11d6077c2bf80a90a262a5c61081b109be11544d78b3e812703ac05c80230832101c04985850362023c251808f09520094076885f10ba1e844278af10dda1dec358873f0c6a170423740ed81da229445385e71b861dec39f863d0c6a0c8c30b887b0cbe22a2076c08f095217c407687b5011e12a40548be30252062418983350f4a053c18287a2812702e445d80eb0c8e190c31f8407081e06440548817103e03b4049879e81d7008c07f40b9817203a6047801b004e039608984a7021502e605c8025073a2d0205cc39d004600945e4839d074202e407284850832101c2fa85f90afd039607481328173101c20780b90c7e190c049c76f011e024c012839d0b3a315416c81a68173023c03fc4a90361008e0808569011e0e8c1ce802311b2))) (q (ReplayFast.packedGroup 6 0x53c03380d7173d053e03381a7173e05446b886950e32019426d83cf129610b4531823316622d8c23f8147029d054654e8afe824b28f46928b3280cf054403340f59b2a3702033c1a900ce035e643805f07aa10b423540678352112c03380db01ae0fcc2888427076a006459680c300f625a45418d09089209b409280b90f95035e22580db01860fcc03d8039085a0e5c4b389691502258c5418dc108921a34342875d0d9a19cc0e185551c361a7c2de8621096a12dc5258ab5034a068c5f085ff0e9a13c4291855b03ba15d418e85ed0f15019e0d480671a4a28e2033c1a9034e00e42168397130a28e458989890466370434686850d121d7436686730df213c42b881c30aaa3bd40ed8e1b03ba1a7c2ba820105c218842f6831d01ea019c06b41a9834e00e421681a907aa38120d4ce351609069e1dd8010816f08cc05b417f853605fc014418b87a20eec6b18cb10e5a05d6754801082e718fc332416d89c200420a9c119076a341c00c80b882a337043428691077635c4008413f8c32054c349413d813e01261dd8048807b00f40ba80d303860c0c33786b7194103fe03280fe8267031c5234105848a061c63740e78ad62eaa024c01b009200440738a8f020a28ac11786b907a205145644105803601240738a8f00ca04cc00840e78186006c024842d002228ac1ea80e7159237e428c8229196a1caa073caa7145502fe2d08664809300440248e9d0d720f441ea80c714dd012674e80bf07a20f540248b04817f004406380c1160a269c51c408788960332024c0bf14dd01060618a8280370044020808702a204fc0b6800b020a08cc0b9804907e625e4032842d072e15540738aa5027a13c42828d710d261a5462d87190aea2d8c31882230a4636b41e1801b090e304c33286530cae341c6d484ae820b0414515417395722b2419b83d11df505b60208087157224540a8415d828e03740c18c7a82a304fc020808700222a3c0a8858a82a71ad46d1415195722a3c1ea803302a2054c56e84e11d5216540ae81350816363c54d415d8e561c5476085231d05054e22580f282a32ae401983d515920cdc2e1413f8082021c56d40bb81862bea047c4e10b55021e0638087002202ec09f810514de10a402783f31b1e398c1da8a4708d213c46b8803d0d26022c35a86c71b46292c4618a6902f6023a0a5c135125904fe032813314c502ee0438011089604fc0a58969147229bc06d80bb1505052e01980c1160a0fcc05686ad15c904fe2258b9f13a62bfc06d80bb1759046e2ae86f0810f004408d83d11d521cb43868eb9010e2a0208dc3d10022269c53140ed866a0a0a06fc0171bb5010600880df018e030c55c8a8f1a4a019456483d10082046c56e83d101862a3c0328233085a112c1fe813f046a03b43858a36827f1cb4395870d0e2a0eac39c83c081db036c3688a8e81bf004400580df157225e451583d500be04fc08d8ac907e6109c6c78b2d0c9216e40c88a9b08fa03b4560411b8236136c547411b857e148c270811a827f28ac2258add01b60414547413387aa136a084c0350b85037e00880df018234845378b05020b0f5402f84da81bf004406083d11d52004439586911ae2021c51c40b98a5a13ba008cb8b021202e41fb8233027e042405c81050022030c21683970296037c051868d0d0a19cc3488b750386155470d869f05fe12d457a80651b9619ac0c98151019e04ca0a5c3f704660124042847f028e308c278801f18f604440b58297014a1a343668b750072362a008c10901720414008814a829f3394257414b9a4a2ddc01c80c315ee01941fb82330eb60e5c00581c301461a3434286cd0d2219ac6e58bff019e064c129814b1652034c5ac813d118e058c0b48191066a0cbc141414b8092021423f814709e21e3a0a2c3f7027f14642a6413d87ee08cc2a6413382d22d62096c56716f104ae08c84c481bf00e401b8b208037006c06f4129803615e2093c01b024d049600d850e8243006c0f141198036189208bc01b083d00ae00d802a822b0fd469f410d84a63d941c4838d199a1d7c75f407385aa01cc10e4109970604141e889ab017104160088ab081ff315c66b40fd89f61a9c01440118022031c52b40e78aaa303a071c6bb1c3502e652b801181c62e2c02f83d50022039c05c8ab081cf2ac41348b82802303f407180111716030407f80e7048a230c6378b59030e2bd4019805f085a0e5c0a98b2681cf03fc57a8b7d009e10a400589c107e636846c78beb0ca62c9c27880e70d8a13ea07fc105048a2bd407f8b82820b2df41ea83ef1705040630585a481ff0f5475c84f90f9e1c2c10a80f98d222512071cb9301fe2e2c02f83d501c61444082855f01f204045588c871a761a1410a80e70806167c2a341058a2200445c5805f020a04042b58b948203017c1ea8101150904165c5805f07aa112c4bb81019a76085437c40e381fe2e2c1ea80e301f22ac41fd8b8281f30afc2918ec101f21c5a071c0ff00222e2c02f83d501c604042b58ab307f62e1a080ca8507f62bba071c0e3172903fe07f8d21172503fe5c5801101fa2e4c01983d5049210ac68684f117060eac06084d915e903f65c5801108962e5406d8af500be15aa07dc24908d900460088a2316e9039e02f86910e2a39245188ec08177002c07540119706004405d8b8b1726) (q (ReplayFast.packedGroup 6 0x152a0d3c2490343013411480ee831f0f5c630417f80b215aa0b3cd5b02fd03be28980ee82a30f9c0a88166831b123c1e2410987ae042200ec609003902a604e80a8821f0f9c35240fb8c0a13da059c555124d005e1768eae800703ec00b85130486345c059801703e6144c1148413048623a461f805103de0a647a285650006043c0c6863f0cc217746c38479092212b207dc0171daa005c6a78243045203ea0c6c00b13ed062e0088b8880e701cc6d44097808e389c04b82f31545049e0938496821f005c0c5810f051e07ca087c4450abe14c4601891f1c62144c6a281cd0cb61974785810f045a07ec24a83cc831723a400b4177829e2bbc0cb8ae882eb111429c817391ea059a0b6c189065e3d220b3cd791b920b6a0acc3bf1212243c18c890a82a7069413841518c1a278a092c0dd1a6a059a090c1731a521992087c6690ca634a200ec5f5003903ee141826d019902ce13586571bad02562708a56806704844728580802f005c0198094807b30ac1aa4017816600f40018a75000602cc00b842b0492343427880fb177e0f5c0848010817f0f7472d40178066005c04a40338a62351413c83e70a95005e01e801714c6005c0018ba5157200cc05f8afe8067005c0018eb51749005e01e80170066043c2228d450a62094c2178125079e3a241e48a3900ae238c05a41258dc629bc29886f70ce1043e0198017021e02fe6a28253017d043e00b81250066043c00b41259d6a1b8c582410f928e131a07fc3cf1ea502fe69c85568173015c6de4033802e00f4515803301722a3c02c8d450dc6094c5648e4907ae1a4c34a870d0d020eac3bf8e2e81733ad400b40b3888a157c718800b190614c41f380b2803336f403b8018816709ac716801997c2149a00bc03d0006006453a8dc119621cb400b8bbf07ae05d200bc0190006005c77e8449013600e40b6842f084e002c2af8c5f079e074c28881531659005e01e800315a2005c00180b3085e000c01c855f14ea2c2c5b28bbf00b206845fe8177091a2ed200bc017000602ce2638a74814f11a41d38d9f021d005e001800b0abe2efc6808247002d00f60618dab007a02560018bcc807b031c01e8003174900f6001803d161501260ce864e807b00f41238233071e191c5b180bf04bd00f600c803901461a343668233002234940018ecd09e22efc5da84fb125629945a4401995a2000e00c80030182012200cc003038e000c07d801b178a000c01e87d9003600641e98035171a052c5a540198006031c00c403d80362edc001842b0492343427880c7007a1a4c35a870d012a187c00c409587760f4c5298e651491006600d8a7a8007000c0598ed50199000e00d8ad70006025400180b1048e11b400d8019003608cc5d388e3048e251204ac24708da029c00d8a7b012a0542053c01b024900f60a78dca803300f45e240038006006c56b400380061ca405380178abe074c28884271b1e2cb41f98191076a005c00c8d6b0172130c7198d06814f006c5db8edf01fe029c3428715024a054600d8bc514f62c3c21a805f07a634cc15f412581862c3a07fc01b00ca05442138bb71dbe15a46c780ff0249054600d8bb71dbe019405380ff8d0a1a444a7403d9de20fea001c01b16ce063401e801b15ae006c5db8cbd0abe15a42c4800301fe026c13684491bae2fbc0a884270a22074c0298d4903c20464232415180360544053404980362c3a01ec62f031e006c2c4803d009209b42248dd717de2b5c00d8bb70ad204940a8c68d0d0a19cc5fd830316ae0564489890106ca16cc13e876511f21b841008262814f358c0538039173904966b180a7195e308401c8037024903fe5798afd0072390c732404980362edc024803d80362edc1cb8065007a006c5db8177000703fc3cb8003189d01265468ae30976012201ecab7153212ec01e414f833a282a09ecc4d1cc9012618189388057027406e802a8037006c5118048821b027406e807b00aa08fc15481511e4a143470940f9845207b2024c10d009203e401783d5089610b40818c5e81f3043407c8a6e821b062c02440f9803603e418083bb002203e4024814f08ba006c09e81a70092053c22e80c3160a365405240f9803605141dd8011009203e40d5810c81f3043407c8049029e117459a8d951911043600d82270e4e030c024814f08ba2c1207cc01b044e053c024823f01f205ac0db810d0a3232646a084090e96058c0d981930d26372a086c3bb002201240a7845d01f205e44ca81b700360a5411380470ace15545a2810d009210b43c38bff000a33ea0dbc0f9018601241dd801102f22b9207cc3bb002206dc00d823f0092089c05280f90d0906de00d823f044e053c0238049036e14640fa81c10f1a02920dbc049029e11740618ae118e61a343ae86730092053c22e80c31306006c1fe80b7160e0a541138047047e0e3c7b2825304ce09ac6e281c11b5208ac71341a782fa05ac0a381a71762051c7158206834f0fd423f8c7b034e31ac0f480de836705ac024842d072e332c3a541b1804a14ea0d6c4770765053e0a7801b028b089c0a2414f8092030c0a78437179106ae032894a835305e45a841a788fe051c0874151839e11ec753414f9daa006a08dc4b90235035e28483b080cf28b40618a928083010458a401b8776006c03381a71ac6019c1e88ed080cf) (ReplayFast.packedGroup 6 0x97c37a8b0106fe04ec0df41019ac211c2076c03d07ae0164043810101da040c124817f0342055e26d8b748207136c5c9410189b62e52076c0590d3903ae21984311629021e01e808701d6112c0018269085e0402075c0870e5208040e4408781d6021c01e872901da040c0b3801b17aa10bc0ab416782ce004421883d71e1d059e218815780363bf41f38e5b091e124c49a852f0a6a111c03a80fd1826063c620812109be195412b410d8386344c6b1410397b610c4080c3d703963182076c0eb010e00f439480ec81fb153460985ff180a0dec09040ed95b62ac400d8ad1088e01d44bc803507ae24d41f385350a5e396c2e18493091e13c42a68c13024217fc602865513bd03ae01e83d701d60fec0e440eb807a0f5c1fd808715b607ec0ab4087807a021c13481c8810f00f404380eb04d22b72075c26908960842043c03d04d22b7401e82690eda00d404383d70b5a089476c4087807a09a456e83d702622ae201ec03d010e29ba073c19d12b50356481800111f9021e01e8087011d02f651385671469023e00d8a74810f00f439480870412023c29b8a80811f2a0c04a83dd17d613c430e40878e5200f41048087041a2a02043ca830896021c51c80f314ad021e2b38a2a807b021c01e80bd03a21ca404781f104da0404075408f9ba2006c5a4801b00b2004409a823716ca230c5da817b011d02f639482010079024630180b4809f013c214844507ba03f45f588f5012102b60b88195135237aa01ec03d0182021a01ec087007a07440f8801b17aa02b46908bd2815b006c2d68011015a2d240188237026a2d9411c88c3079e2ed45f58e6302f613c42348c8b021a2e92056c0ad079e02f201ec08701ce03542258b05179201641248b8301da1f645a08031026a040c6c6819d0b561a5434b816b02f61a043608d5d1762020c0df821506fa0a0c4e28647007a39b2076cb8308662d846d886930d6a181c5a0824f1cca2ec2073c0d5160a2f2c02c85ad12062e0a06ac0d501ce14dc58940e781ce14dc5ed40e79d3a016429b80e681ab0f745f584f10852013c1d984691992035458a8ae515ea04d40768aeb11862c040bd810d1d3a2bfa086c29b0ae21aac01440ed99922b9409a8031162a13c41ee83b308d235cc354875d0ae103561ee8beb09e210a402783b3021a230c06a8b95177603b474e8bac81db33245a8817b01d903562d6805912063a7406a410d885233240868b9516a208dc5b7410d9d3a016421480d5021a08dc2b58b5a821b0164664856b1661035602c856b16e902f639d8e1c810f021c00d810d017a3ad45df40bd810e043400d844b00061e245e98729010e059c086878901aa0044270826d003600bc0cd8b49026a31cc327868903261a045f680570179066e1f984e1085e006c4fe8a011dfa09b4224805308fe03746c780850e7a31b420484f11d0616a45d285330c9a370434686850eba1b34392876b0ee233546c3845908ce31ec08884870922060c14b84dd09ae0b6c5da81dd03b2067c0cd840109720b740ff81c50dea15d431985c481ab006c00880d516c904360438729021a006c1008bbe821b059c0438729003608245858a03002210546578c891b8231cc10b8bb5174a04345a44167810e059c394801b158a25bc38e41678e5202a610481c8810f1ca404380a91592006c5df844700ea2f2c0f3802f08962e0c0798bc90e262d8449a83e70a6a396c2498c1309160b0411882570bfe0a8c24f84f1173e0bf40e182970d92321a091c20b0cc902a60438b05159234ac5e54087810e02a409181c90036004429283f3120e2cb46c88ba5176a11a45a48163990e04d40b34123839a112c00d8bd501e62e2a054c0870e52048c1068a2304262e4c06a8b6d03960f7c2b98075043236b412980a917ca2d3c0c9816284332f6c5d58b09190d084e1068ada8247084c0918a2300ea2eb46e0868d0ce60f7c2b98dad1dea094c5f28193172a138406a8b6f0152058c5a841238426112c0798219024613c436c42198b5a1544218802f16ea284c6e083cf18fa1a3465885730c621d8c39685231cfe166426f864d0cc5084e2258add042303cc55841238246321a0f5c60d03d508362888cbb07ba109c2bd85450c1614bc683420b9a32191c1a941ad829e172a0abca8f15ba05fc55c40d7884e158c68480d68123334c28f8090801f003c0ab416d8ab20f620b1c1350c9d03f61ee81ac81db11a409a829b01f902f60418215089209b408080bd00261cf42d3852d003e0fcc3b5854d1a0e231c365826d0202112405e801f00260ecc1db873d081214542828e8302d2266c0b1816d0a7e03b2104c44507ba23d4298846318060062102c71d0021080622283e703fb23d47a940a3807212f405140ef848603ba0fdc3e71a7907de15381f683f308a429341f7847e23a4289822913f1078e0f1899a83eb323c62741e59b5607920f8c01b161507be00d8bd483db075422940f7801a03da0f5c60b079507a6008817d175d079e76389e4809304bc270804883cb006c54541e391da24fc71541e1845e1f52068ccc711da03440d741df8a0e350a0edcdab160d0756334836f0cc5074e00d8ac483a3006c5df41cf9b562b720e6c01b17a5072e2708b928393006c56840938cd2024c33341c79cb63a04247864483832e9c14d8b4a836f25446e041b387d6)))) (q (q (ReplayFast.packedGroup 6 0x23e0058233000e01a41e7803909be11342bb854d0c62198c0ea8aec80e7002c02e8007001236ac03483cf1ac61a343ae8bad016e002a030c00b00ba001c0048dab00c2245c5ca4061801636ac0964009801601740378007003610cc01c807d046636ac1f5807300c237043428cb10d221cb42708e7f089e0f6c77c819d1ad2153438f8b450012018c27886d70c9e2fcc09b821a80c3006c03084e10b5a0352039c07300160fac6d5823300722e1c788815a80e700e45b840678072159c5c3405d80ce002c14a8007044e023c03483cf0022358c342869100ba08fc0ce892b1c7e015c1298bdf0eb63d941c4807280bb006c0088d6300161a2c360819d09c224ac02b8f2f17be04bc0dd864f00b9023e0058227000e006c219803913ca00440ce86990ce6025412983fd011e08fc7b2838900e6025a04ac0b301521a12047c01109c2067400d8039001602540f48c890d0a1a2c34886c11ad206ec02b812f1af5019e00380b9017a358c27c868d0ce61b343ae803b001601f42aa8575021a095404740618072002c5cd8dab1741001e00580c7001601840618ab100ce2a3c005800701ce073c00583fd0036011c14a823312e22b5453f838f04ce09ac6d484b31c4d001e0ce800b008e138411980e707fa07246d581e1139a2b0c54f812f007e05ec2a681bb0b5613c435f8009000e155462d808b0db6386c078831d0ae9019e558800b00c2030c03e80eb150e3ba403340eb801603ac0738ab080cf079403340eb839e0722030c0391556138400580c3151201840ce8dab12aa2b3205ec01b174902e601c81d0815b015c3bb40a98d2230446f08e48812b00e400d8bae80c300e40e9405b85a23a7a01cc039001636ac02d40398036016c01c844b00062f4a01cc00b00b636ac00580c303e2002c0a2800b00b636ac030801b0866002c03e855507ea2e9411980391b820b2434682550eba1b34339854d09e215d4047c1c318ca386c0ee82e11a8e0e6a043c009010d018600580c700160a54054805b8016030c02d81f103de018402d801b17a6002c063856715a10186692800a80b7002c061842f00b6023c04a8b9315ea2e546938060812b002c692805b17b6002c0618b13033a14ac6c08baa811f002c063805b1a4a2b6a030c16d16e9016e005805b00c214ac5d6406180b62e5401e8b15033a138450e800b018e2b7450c842f00de0f8403e8dc10d0a1a2c34886c1033235a471f8233001231fc0978061037e13c4043c92317e5016e00580c7007a0f84037805b1af601842788087011e159c57a408f8b5a154473c40878b5a021a02dc08f007a002c1f0806f046631fc03084f102b6016a047c5ad0016031c01e808795620224547406180de0f8424d405b8ace2bfa01ec0c3001700f402d801b14ea25a40308a83001603fc030805b1506021c52b801b14ea02e426d408780b61ca4043808f0182006c1008a34811f016c0308040810f016c056808e80c3018402d808714ae025473f819d12a5021e043805b1471021e060808680c3016c0308a80810f006c02d8061089602b453b801101e602f2030c01b00b629d4056805b0896000c0438245049e030407e896312ce04cc51c806101d6292a07ec05b14ad03ae0c2838f0c8e048a056c05b14561ca401e805b010e02b41ca803b01d610bc52b896914722a0404a86bd14961c7454185ad122e04e47378a63096a05ac0f1814081d701d4058844b0e5200f402d8087015a295c54080f31b7a0102056ca2b0896033405683cf1cb6124c2b98075088e3b1c123844b0006295c541858d0a6a292c24581f70462298c071c55904be094c08640ad8076047452b40a79ada1a12043c05b0e52021c00d8a750402295c54180c1147202540ce80a712aa2a02053c19d1506253434986db19ce069c5314089833a254c74340878112016c01e8729003629d41008a2b1506021c5158a571506189c3908cb10e5a10c434287250d1a1b3400d8a75007625a404e83950896111c03a80f31502156434f84b507ce24d472d85350a5e025475484870926123c24580fd1826048411884f10a2604a4334864d1a3219dc531849f09ba070c51480a703262752044c05b01d6292c534830314ae022422580c1147210cc0ca81011506000c54080ad0012001c07141018ab209744a686930d6a1b6c076c23d02a903ae02d8089007a29a452b8a4b145604f4390408994d2295c0b88a4a810f0a7451c405d82fa2cda02dc0870182006c02d803d0e5201744c5871d1615017602c83d70e52017426d805902ae07e4008405d87ae112c0018059020601744e0820480bb10cc1eb84f90dbe1ee4385870f0d221cbc08f405b81d6021c01e83d7072a1ca40768b1515ea042475484f10e5a1cac397808b0d02016c589824900ba2bfc6ae816b0ab216f457587d915ca04d46b08089000e08547998a1a80bb092421583d715ea042401a8ea90e5a1c341d485ef0e5e1a04045872b09e2262c4c4898501320e5427a8d170b06160408c854f0ac2190c2ee8e6d023616f422c8b010cf62bac39a87d902022b94003813519f9016e1eb8b1515ea042401a8ea90e5a1c341d485ef0e661b0c39786810e621d8c39584e11312261400d80eb072a04c42a885ad09e62bfc1208229191e046c25b85c50cf61d0c39a87530202017402d84e51ece1664129825b09a6) (q (ReplayFast.packedGroup 6 0x15c036806b0556040407f8bfd03263d245ee864b1d31040604f814f02022ff207ec0b108723242066c229013e08fc74580211e5e033207dc16b08d219da031c0fb01fa018c56440e581ba01440c182a91c563a9c08f80e5094a046207dc063014d039e02c83d30e82372a031c00b027a018c064806e80c704f409c800501ce032407580591b1a1a4c34a86b50e1a1a0407d81031cca018a081c059019203ac6c686930e1a1a5434080fb0db61ad40ce81030cfe017207dc4c90192012c0c080dd04020502073c0051b1a1a5434086930e1a061c025805901920914057840b021e05140598d8d0d2a1c640ce843d006a01641ca80e7007a01741e98c190d463144607893b0912080c07d4145830e012c06e8141992a0f4c01e413d956204f409c4095812a152209ec0b709920fe4100813b9b1a1a5438c819d087a00d456883d318a21a8c668893a827304dc07e81370267032c5154087818e00da005c00307f2108c0014005800a002c5a04005800a002c043803104ee028434286911b1a2e0a043c00b014e110c4978ac8801700140058087133e02c41fd83d304022d22005c00b010e110c4978a9a812b148c3514087800a021c02c894b01620fec26483d304022e2a043c005001603242648035156208040a583d315a1002e04780050992002c1e982010079002e01a814b00dd00160058a6f010e002c0028a7500ca10e401d8095147606740a08bfc812b01944a58a56810f021c04a80fd884a1a3a04ac00b1455021e01b800b800a021c06580a9018e025c04a81ab0015021e06580fd000a04cc02487c1010d04ce07e800500de06ac01e40fd819604ca078cda300b900166d58005088a03c41f181fc81e336ac07e80f10e3904de01b8133818e02da095c5cd0bb1045e095811680cf05bc02e402380ce008c054413188860f943e1412f9b5600f2048c059021100162648956800310fc12e896b000a0004048412d9ae200f2019c2290a2607cc47482a7194a35040198c3f14b504a66be8c8c80530da401441239d8e071a08fc18303c504762608466823734ac52b41198812115a084c43f0211043614e8096821309746038ce681ef0a6c07b81dc800f001c0e04103800e0aea080c0070eb103fe0038ede81fb001c4af40f1800e2582077c007141903ae0038bb681cf001c50340d5800e2e4205ec007141d02ee00389b88173001c5c740b7800e2b5a059c00717ad02b60038bc68153001c5de40a7800e2f1204bc007170102560038b3e811f001c5a54089800e2912043c007164901ce0038bd880df001c5c64067800e2d7a031c00716d101760038b668093001c5a34047800e29ca020c007174500f60038bcc8073001c4fd4037800e29ea00dc00714a9005e0038b9c8023001c5d3400b800e2b1a004cb0f000f00f400580090896001c0018b148017002c06180170012001c005823300360fec1e880110ab22c2c57f89cd038604347668ae504a613c45218b01048e097a00dc00900722c1200bc00b018e002c0618009151d0046008800a8013002c0048011808e001c2258003044e03ba004c049002200dc004801b086602c42258007000615a40058041007613845d68bd507d206741fd85b104661d9c2a689cd0da613c40d48b5118ca2ff43278063002d010600880070896000c02040498016001c0638049002310cc02e816d001608cc008805d0012006c5d289cd033a132c053872080bb002c0638ab91bbe0022020c039179500de004801b0866112c0038003001600dc020805d00762f542708e6f046627340d4405d8082002c00380c70093112c0018adc8083022400440378016001c06380090896000c01c8011159a2e8427088fe802310cc008816d00722e7a008c0390016031c56440098012112c003800316ea2e54219816c8013002c0638ab0800f002c06180071626002c0048227000e00440248036802300440208009001613840ce894b015a193a004c0410016030c0038037001201742738ae680bb002c01b8007086608cc6d589cd16a605b459940098016030c0038b1300820044639868b0d821a143488179001600dc0048313000e10cc0cc8dab09c206746b4864f1c7e06f40318bdb1422285409b82610a35002600580c3000e2c4c0038bb9001600dc0048233009327345a74009886600240be87210d0a1a440cc868b0d821a34366803b000e002c03e81cb1756284450a829b033a252c71f8ee71246075a020c00b018e001c56d4037800e0732008c0071725002600380391791001e0038011006e00ec00580c3001201f40f88dab077a16b402040118016001c01b801100de00ec0618395001208cc6de8af91e3e148c0d940378012001c005805d0092030c0058039085e089c4e68aef15c2138401b81791cde16b40ed405d8016030c024800b00de0fa40f58039001202ec14a800715de13846e08cb10e5a39fc38e8b068093002400d80390016030c58140098012002c02e806f1e5e002c02e8dab001201bc003804900d20f3c6bd812f00ce0a740ce84e10c9e2d42033c00b1b56018614e8b948093002c004822700ba001c6d580670ace002c037803907d227346bd804916890026005805d00de001c00482331b56018403984f91df2023c6e084330d0a1a440cc868b0d82245c50c84f9001601f40d4819d125638fc0de8a1d010d) (ReplayFast.packedGroup 6 0x16012800500022b740198395007e01642a88c0f006615442648395004a00fc00f843d000202c401a8aa5156236343498c5b0de212d41fc813b088200a4012800112f2132401983a5003e00142b480b109c6015c3188c931e42001c55c403580ca0096064801f0e52009402e804b04de11a401f801f004a017402180a7006a0014039805900de363434981090e1a00441d480f900fd012e019801f004a017402180a7072a03740c0800500e61544077804b013200fc02c843d00de06746c6869301ce0424378803d002212d443588ed1b0d010e23f81050a15009600f80251ba2029a012c033000a0094039403f8086021c01f4043819200fe000813300c9009625d839508221a6c12e8d58803f0094064803f014e009474e801e807f00140398025007e010c02680370122004201fc02500ce02ac03780670812067401f806b002100fe012806f006600140398551087a01841ca8d0f00ba00fc0ce80c7048200dc09a814b1b1a0f3c34b86c10452016c075817b037606e426f837d1e95016e37e80050162097c2a5805b138a0594107406780de06740128067015e01ac120801080d700146c0807280cf0014039806f033a019c6c0801080cf01bc012843d00c205ac01f819d018e090401b81350296363409483cf0d2e137c36082290372152c1be80930505009600080b70002019c5688061019628ac0028add156200945648c9f0fae2ae2033c0cb006600140008add0aa225e44ba8061087a1104271801b0ede01145648ab10812013c60983951a1e199c3348d1b154a3464160837b029a05a451780e1139d009e16882d5004d018e0a68e690586293a030c08f0002032454d403380c20324019800500022b746ef8ab080c3019401980610d261b6c0028ce700e501860638037000a30dc039403380c60184059803300cb000405b40339aba05ac215800500e600cc075824f0496023c02e80d304ba38a2019c001026e0014039825d087e016405a86930db61ad46ae816b00de00cc3ec805d032a0192019c0b1000a3574126809900650196181825d0ab203b2031c0610192000456d8513056d0186008800101922ae2012c03f07a6052a003c0dd013a0fe411480510a9a152c0d880250be61104003804f0bba304c311866680af03741fc809d0cd207540f68663050217242e984c31a323cfc2a5816900a224fc0d781b10926330a027c2c505a201dc0a8404580f214d448c401b884228fa000c01b000a032c03980cb0002028c00840018196000414e8115014d00c608580fb022100a60c1899b11da37640d782d502e5001e23c8006804f346c1408a4e8037009c695801a800300040594027806e009c14e801a804f29bc013866d148d006e00280291796006c002805912562e52014c005004e2d443368072804f009c0188005008a2a040008a82804f009c52c80288063001402c894b172a00c4013802900c20f8c22088f31706011e28e8cbb002635fa014c00500522e54014804700fa046a023c02914ae01160658026806300045c94029835606740138029087e05e462180cb14e900a60d5800517a9009e00280730052009c086402998e61a143488028804f009c292801f80de007c6ef8010805309746ee4027800a02cc00080728047000c039402189e2145c33b85dd08d2001a00fc00500e5006e0028a82802b036406a400b80f60fcc66a85fe800f123c08e4005800a1e4c0378007001600140ce801b003e019c00a401f88fe014c06e801f02d603fc08980eb006e0aa46c688e30021007e0ce8015887a005200dc0070036019c02e87970d0a387a00dc005001633cc204847f18d60fd40a3800700a602c406e815d01a204440b580271846015c0b0400b80de001c005801b0526022200dc19d087a05e400acc43006d002e0378007011e252c032812e800f00140038dd1016d001e09b80b700de001c0d686930d6a03c40474007800a002c46180eb000a0f747318469011e1bf409a817b009e36340038028801701bc0058005118603ac047812d006204d4349814b01161b1c1e78e6317d611a42788c8b01ee0042005c08f007a04fc02e400580c6002c00d8015003e00144f68018803f0a4c04b4015802a006c5374019888a0f8c47a82bd0a6233d400c801f002606341358c03190a326c1b88131093e15142fd81108037002c1f3800b088a23d4264871c802b36ac005c00b0029005e0a181491b0e1c8c66e4015802a018c002801701962efc4f6801b00461a1464383090149006e00a8443000a02c401080e50035008600a801700c6032c5df80b102ee027c21c8a6f040e310a00bc01500c6032c05883fb002e0f4c6b180210d09008e38a869108861dbc2058e3109c610e40328bff04a6169c2d485230a66195c1e18d87090e330a010c6911b1a2e2a00ecce30239006e1fc844309c60e3c3b786670cd23d7c20586571e8e08846c38a2f08f2007413c8e44802f295c3e08a74802b008c0318015012e005c07a80a8802b018c05883fb0036018c05883fb079e008c00282331df200840a38015008a15345b1812b09d614840938481095d008e031800501fa011c04b80ad015206741cb8dcb004631146ab8692808f02c41fd806b0037006c02c83d31256062a00dc01b0f82011a035c0b104520fec1e7875b019a03ac01d80fd0aca1ca40a38f2f01be))) (q (q (ReplayFast.packedGroup 5 0xf9c22380ef126a14d4394804f182614bc72d848f01d219a402380a711d2000c090806d0012091c736853f016e01cc07180108013006407580650002006407580031a3203bc29a8729182614bc03a88e90cd236b424f80090056006c083807f036a06945e88be105f9006e68c8881024a17244ef40098322002415681588027006400580030035002e00c80ef00da1ca4012871d004e02dc01e802d014e288c00881b700020064013806d016e03bc39480250e3a00f401680a7086a001402f844904da00a43b5801317c21d3400584770a460072016c2650009004e000801901de1ca4012871d007a10d400287711e82054c29180130d461cf4053402980020b1416881a300e1009e00c80b2804300840594025803202cc00c806d0043000403780f300e5007e01c80db0179006e0358000803303140004009872208c451440078136000600480070cda009400d805b0002006427884f9056e00a2000c00700120324026866d004a032c00286f3006e1104019803b0142370472e80010052039402c40198036016c004800700960324026866d004a00143798037003200d42a8843b072a1a34342875d065201642ba863100ad006e00480070cda0094033804d004e0012004c0210012006c00383e3003e3d4a00dc037003600940108005000e0fe421a844300f20f4c64386850f7a19d438a821509e20252010c01b00120094033804d000e001401a8021004f29643798036804301f41ca801f0086001c02d83fb0de615441e7803700660114220817918e62dac027868d00b21d74013802904521104022804f09c6304c2a6866703be19a43118020804f010c0198179000e154414684f908d215d431884e3145e29840a6401b804e001c00d8036804f009c004802d00ce0132016c477000e0fb42348421005a0ed464f80330052001c021801f000a058c282803f09c619144cc402d800e0fb40168055075e0014014805f008600cc09a8dc10d121a041ff8082804f0eec00383f101120fb451784e3004e018a044c793000d021e0af8c4e80af138c02b40319b0e00c201dc03b005e29ba03fc933069e03aa03dcd4b09ad01e6497804c80ef10d40fa404b80f61324062804a80db0304033406b80e6036c01e40678192001a01ccec7007101960be80b680c33ad40244001800208ea02dc001162501660008aea809b0004547404b80022602021c00115c900fe0008b00806f0004585403580022c52019c00115e900a60008afe804b0004582401f8002262a004c001130d001e0008008800b000400280c301960022002c001006e031451c40018002009405b801f004a0014000866d1591) (ReplayFast.packedGroup 4 0x65c25d800f0056003475a80770081003600e816f000a00bc050868517f60a1c793800d019e065c6d1868d0d9a006400880a70002014c23f8449000a007400c8729005e363c04280ef081613c40ee82970222006c00b402b800200740b78005005e02843428bfb004a065c0078da30976006475a80770091004e0008025000a00740b7802f01421a145fd868d0ce609b400c8729013e00240cb8da3050e0bfc01580a70026155433f88f701d6012411f80bf07ba2f942498189011a048c1a940138032009401580a700aa001400e802f1e4e033c0cb816f01421a2c360868517f61a34339872908fe1d842aa867f11ee03ac1548a2109be00f41ee80128057001400e802f1e4e033c0b780a10d0a2fec6d18197003200b40158061000100ae0008051003a00b401c8005005e02843428bfb0d1a19cc13687290452087c33f80eb055239347b284f1071200c2008c01d00d2001401780a10d161b0434686cd09f20a340ee8bf30be202041e381b8800f000400383dd001202fc247844700320044394842701ae144408b857e803f006400f80298012017200fc01d000a00bc2ac816f010d007600080c50002030405b401b80021cf43b84013800209b45f2817507163d52008c01f0001002600c800900dd002e2ac807a8013000400c800b0026)) (q (ReplayFast.packedGroup 2 0x1ca425d80050172000c00a80d5088e24d41f38007087614d42978e5b014e013c243848f072a304c07481210cd2193426f800a800b000400e8569001200345ac8019013e001464385550d0a23dc0c58eb50041003600c80290032003400f8022801b009c0008025003a05bc0028019005e02843428bfb0026) (ReplayFast.packedGroup 0 0x1001200345ac80190176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23554 : (runProg 6 (evenMask 217) (s23554,get4 s23554 0) p23554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h72 h80 h85 h88 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u120 := (R u128 (R u116 (R u88 Z2903 88) 116) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4268,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R (R Z6579 u46 46) u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1885 37),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z161,Z4530,Z161,Z161⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z6871 u46 46) u110 110),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R u108 Z2159 108),Z3353⟩,⟨⟨Z498,(R Z5090 u22 22),Z498,Z498⟩,⟨(R u21 Z1449 21),(R (R Z7122 u46 46) u110 110),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R Z2567 u52 52),Z3615⟩,⟨⟨Z702,Z6130,Z702,Z702⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7445 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2801 u120 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4340 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u88 Z1022 88) 116),Z6714,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,(R u101 Z1932 101),(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4604,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1331,Z6922,Z1331,Z1331⟩,(R u108 Z2258 108),Z3412⟩,⟨⟨(R u91 Z544 91),Z5171,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1512,(R Z7188 u80 80),Z1512,Z1512⟩,Z2592,Z3661⟩,⟨⟨(R u47 Z739 47),(R (R Z6212 u46 46) u110 110),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7529,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2850,Z4072⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4408 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),Z6754,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u101 Z1985 101),(R u128 Z3188 128)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4680 u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1379 91),(R (R Z6986 u46 46) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2320 101),Z3472⟩,⟨⟨Z593,(R Z5594 u120 120),Z593,Z593⟩,⟨Z1540,(R (R Z7251 u46 46) u110 110),Z1540,Z1540⟩,(R u116 Z2683 116),Z3752⟩,⟨⟨Z830,(R (R (R Z6328 u46 46) u80 80) u110 110),Z830,Z830⟩,⟨Z1788,Z7738,Z1788,Z1788⟩,(R u57 Z2924 57),Z4134⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4468,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1168,Z6798,Z1168,Z1168⟩,(R u57 Z2080 57),(R u128 Z3306 128)⟩,⟨⟨(R u65 Z450 65),(R Z4728 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),Z7043,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u47 Z2444 47),Z3536⟩,⟨⟨Z665,Z6000,Z665,Z665⟩,⟨(R u27 Z1565 27),(R (R Z7356 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2732 101),Z3823⟩,⟨⟨Z911,(R (R Z6512 u46 46) u110 110),Z911,Z911⟩,Z1848,(R u57 Z2947 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4290,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R (R Z6606 u46 46) u110 110),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1891 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z166 u8 8),(R Z4544 u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6891,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u47 Z2181 47),Z3375⟩,⟨⟨Z504,Z5115,Z504,Z504⟩,⟨(R Z1494 u85 85),Z7137,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2573,Z3620⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z6147 u46 46) u110 110),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u88 Z1634 88),(R Z7453 u80 80),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2806,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4352 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u88 Z1028 88) 116),Z6723,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨(R u72 Z287 72),Z4620,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1350,(R Z6935 u80 80),Z1350,Z1350⟩,(R u108 Z2267 108),Z3418⟩,⟨⟨(R u91 Z557 91),(R Z5210 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1525 u22 22),(R Z7199 u80 80),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R Z2616 u52 52),Z3670⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6258,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1734 u38 38),Z7544,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2856 u120 120),Z4088⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4424,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1137 88),Z6771,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u101 Z2000 101),Z3202⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4688,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1383 91),(R (R Z6995 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u47 Z2385 47),Z3491⟩,⟨⟨(R u108 Z607 108),Z5956,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1545,(R (R Z7259 u46 46) u110 110),Z1545,Z1545⟩,(R (R u116 Z2696 116) u120 120),Z3774⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6369,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1814,(R (R Z7756 u46 46) u110 110),Z1814,Z1814⟩,(R u121 Z2931 121),Z4148⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4488,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1182 88),(R (R Z6833 u46 46) u110 110),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2117,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z471,Z5041,Z471,Z471⟩,⟨(R u27 Z1400 27),Z7058,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2511,Z3566⟩,⟨⟨Z670,(R (R Z6008 u46 46) u110 110),Z670,Z670⟩,⟨(R u91 Z1580 91),Z7374,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2753,Z3829⟩,⟨⟨Z924,Z6540,Z924,Z924⟩,(R u108 Z1853 108),(R u57 Z2951 57),Z4212⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4308,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),(R (R Z6661 u46 46) u110 110),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1895 101),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u72 Z184 72),Z4560,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6898,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2200 108),Z3382⟩,⟨⟨Z509,Z5127,Z509,Z509⟩,⟨(R Z1499 u85 85),Z7149,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2579 116),Z3639⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z6190,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u128 (R u88 Z1650 88) 128),(R Z7466 u80 80),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,Z2813,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4368 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z6734,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,(R u37 Z1961 37),Z3158⟩,⟨⟨Z300,(R Z4640 u124 124),Z300,Z300⟩,⟨Z1356,(R (R (R Z6940 u46 46) u80 80) u110 110),Z1356,Z1356⟩,(R (R u108 Z2274 108) u124 124),Z3437⟩,⟨⟨Z566,Z5341,Z566,Z566⟩,⟨Z1530,(R (R Z7209 u46 46) u110 110),Z1530,Z1530⟩,(R u116 Z2626 116),Z3694⟩,⟨⟨Z783,(R Z6294 u80 80),Z783,Z783⟩,⟨Z1759,(R (R Z7691 u46 46) u110 110),Z1759,Z1759⟩,(R (R (R Z2881 u24 24) u52 52) u64 64),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4440,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u85 85),(R Z6783 u80 80),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R (R Z2034 u8 8) u38 38),(R Z3233 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4700 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1388 91),(R (R Z7003 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 Z2392 47),Z3509⟩,⟨⟨Z634,(R Z5971 u80 80),Z634,Z634⟩,⟨Z1549,(R (R Z7281 u46 46) u110 110),Z1549,Z1549⟩,(R u37 Z2703 37),Z3784⟩,⟨⟨Z883,(R (R Z6378 u46 46) u110 110),Z883,Z883⟩,⟨Z1819,Z7774,Z1819,Z1819⟩,(R u121 Z2935 121),Z4156⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4500 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,Z6845,Z1194,Z1194⟩,(R (R Z2140 u44 44) u46 46),Z3322⟩,⟨⟨Z480,Z5066,Z480,Z480⟩,⟨(R u27 Z1404 27),(R Z7073 u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2541,Z3574⟩,⟨⟨Z674,Z6068,Z674,Z674⟩,⟨(R u91 Z1590 91),(R Z7401 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2776 u22 22) u38 38),Z3839⟩,⟨⟨Z930,Z6561,Z930,Z930⟩,Z1857,(R u57 Z2956 57),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4324 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1011 u24 24) u52 52),(R (R Z6665 u46 46) u110 110),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R u101 Z1899 101),(R u57 Z3111 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4580 u124 124),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1319,Z6909,Z1319,Z1319⟩,(R u108 Z2250 108),Z3388⟩,⟨⟨(R u27 Z518 27),(R Z5162 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z7178,Z1504,Z1504⟩,(R u116 Z2583 116),Z3645⟩,⟨⟨Z729,Z6203,Z729,Z729⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7516 u46 46) u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2827,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4384,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z6742 u46 46) u110 110),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u37 Z1971 37),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u72 Z331 72),Z4656,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1368 27),(R (R Z6953 u46 46) u110 110),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u47 (R u37 Z2290 37) 47),Z3446⟩,⟨⟨Z579,(R Z5441 u22 22),Z579,Z579⟩,⟨Z1536,(R (R Z7242 u46 46) u110 110),Z1536,Z1536⟩,Z2639,Z3712⟩,⟨⟨(R Z798 u8 8),(R Z6320 u80 80),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1763,(R (R Z7720 u46 46) u110 110),Z1763,Z1763⟩,(R u57 Z2915 57),Z4126⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1162 21),(R Z6790 u80 80),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2064,(R Z3263 u111 111)⟩,⟨⟨Z429,(R (R Z4712 u120 120) u124 124),Z429,Z429⟩,⟨(R u91 Z1392 91),Z7014,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u47 Z2404 47),Z3517⟩,⟨⟨(R Z642 u5 5),Z5992,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1558 27),(R (R (R Z7301 u46 46) u80 80) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3811⟩,⟨⟨(R Z905 u22 22),Z6496,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7806 u46 46) u110 110),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z2942 121),Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4516,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z6854,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u108 Z2147 108),Z3339⟩,⟨⟨Z484,Z5076,Z484,Z484⟩,⟨(R u91 Z1426 91),(R Z7080 u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2560,Z3602⟩,⟨⟨Z682,(R (R Z6080 u46 46) u110 110),Z682,Z682⟩,⟨(R u91 Z1597 91),(R Z7409 u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2784,Z3858⟩,⟨⟨Z934,Z6571,Z934,Z934⟩,(R u116 (R u108 Z1861 108) 116),(R u121 Z2980 121),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4272,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),(R (R Z6580 u46 46) u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z162 u8 8),Z4532,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z6872 u46 46) u110 110),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,Z2163,Z3359⟩,⟨⟨Z499,(R Z5091 u22 22),Z499,Z499⟩,⟨(R u21 Z1455 21),Z7128,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u116 Z2568 116),Z3616⟩,⟨⟨Z703,Z6132,Z703,Z703⟩,⟨(R Z1629 u64 64),(R (R (R Z7447 u46 46) u80 80) u110 110),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2802 u120 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4344 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1025 116),Z6717,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4608 u120 120),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1344,Z6924,Z1344,Z1344⟩,(R u108 Z2260 108),Z3413⟩,⟨⟨(R u91 Z548 91),(R Z5175 u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,(R Z7192 u80 80),Z1513,Z1513⟩,Z2594,Z3663⟩,⟨⟨Z761,(R Z6234 u80 80),Z761,Z761⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7531,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2853 u120 120),Z4076⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4412 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),Z6755,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u101 Z1987 101),(R u128 Z3195 128)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4682 u124 124),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1380 91),Z6990,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2322 101),Z3475⟩,⟨⟨(R u108 Z595 108),(R Z5829 u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1542,Z7254,Z1542,Z1542⟩,(R u116 Z2689 116),Z3756⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6337 u80 80),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1791,Z7739,Z1791,Z1791⟩,(R u57 Z2925 57),Z4136⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4472,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R (R Z6800 u46 46) u110 110),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u121 Z2093 121),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z455,(R Z4906 u22 22),Z455,Z455⟩,⟨(R u27 Z1397 27),Z7045,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3538⟩,⟨⟨Z666,(R (R Z6005 u46 46) u110 110),Z666,Z666⟩,⟨(R u27 Z1566 27),Z7362,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2734 101),Z3824⟩,⟨⟨Z918,Z6525,Z918,Z918⟩,(R u108 Z1849 108),(R u57 Z2948 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R Z6607 u46 46) u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1892 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z167 u8 8),Z4548,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6892,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u47 Z2188 47),Z3376⟩,⟨⟨Z506,Z5116,Z506,Z506⟩,⟨(R Z1495 u85 85),(R (R Z7139 u46 46) u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2574,Z3632⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6148 u46 46) u110 110),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u128 (R u88 Z1641 88) 128),(R (R (R Z7455 u46 46) u80 80) u110 110),(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,Z2807,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4356 u22 22) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,(R (R Z6725 u46 46) u110 110),Z1029,Z1029⟩,(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨⟨(R u72 Z288 72),Z4624,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1353,(R Z6936 u80 80),Z1353,Z1353⟩,(R (R u108 Z2270 108) u124 124),Z3420⟩,⟨⟨(R u91 Z558 91),Z5230,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1526 u22 22),Z7204,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R Z2618 u52 52),Z3689⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6263,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1735 u38 38),(R (R Z7554 u46 46) u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2857 u120 120),Z4095⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R Z6773 u46 46) u110 110),Z1138,Z1138⟩,Z2011,(R Z3209 u110 110)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4690,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1384 91),Z6998,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u47 Z2386 47),Z3493⟩,⟨⟨(R u108 Z611 108),Z5962,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1546,(R (R Z7266 u46 46) u110 110),Z1546,Z1546⟩,(R (R (R u116 Z2698 116) u120 120) u124 124),Z3776⟩,⟨⟨(R u65 Z859 65),Z6370,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,(R (R Z7757 u46 46) u110 110),Z1815,Z1815⟩,(R u121 Z2932 121),Z4150⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4490,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1183 88),Z6839,(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2126,Z3317⟩,⟨⟨Z472,Z5057,Z472,Z472⟩,⟨(R u27 Z1401 27),(R (R Z7062 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2516 121),Z3569⟩,⟨⟨Z671,Z6018,Z671,Z671⟩,⟨(R u91 Z1584 91),Z7375,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2754,Z3830⟩,⟨⟨Z927,(R (R Z6545 u46 46) u110 110),Z927,Z927⟩,(R u116 Z1854 116),(R u57 Z2952 57),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R Z6662 u46 46) u110 110),Z985,Z985⟩,(R u101 Z1896 101),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u72 Z185 72),Z4568,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6899,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2205 108),Z3384⟩,⟨⟨Z510,(R Z5134 u120 120),Z510,Z510⟩,⟨Z1500,(R (R Z7160 u46 46) u110 110),Z1500,Z1500⟩,(R u116 Z2580 116),Z3641⟩,⟨⟨Z724,Z6194,Z724,Z724⟩,⟨Z1659,(R (R (R Z7476 u46 46) u80 80) u110 110),Z1659,Z1659⟩,Z2815,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u88 Z1034 88) 116),Z6738,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,(R u37 Z1962 37),Z3176⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4644,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1357,(R Z6944 u80 80),Z1357,Z1357⟩,(R (R u108 Z2275 108) u124 124),Z3441⟩,⟨⟨Z570,(R Z5431 u22 22),Z570,Z570⟩,⟨Z1533,Z7212,Z1533,Z1533⟩,(R u116 Z2627 116),Z3696⟩,⟨⟨Z784,(R Z6313 u80 80),Z784,Z784⟩,⟨Z1760,Z7695,Z1760,Z1760⟩,(R (R Z2882 u24 24) u52 52),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R Z6784 u80 80),Z1148,Z1148⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z3239 128)⟩,⟨⟨(R u1 Z411 1),Z4704,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1389 91),Z7006,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u47 Z2398 47),Z3510⟩,⟨⟨Z637,Z5974,Z637,Z637⟩,⟨Z1550,Z7290,Z1550,Z1550⟩,(R u37 Z2708 37),Z3786⟩,⟨⟨Z885,(R (R Z6380 u46 46) u110 110),Z885,Z885⟩,⟨Z1822,(R (R Z7784 u46 46) u110 110),Z1822,Z1822⟩,(R u121 Z2939 121),Z4160⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4504 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1200 u85 85),Z6848,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2141 u44 44),Z3326⟩,⟨⟨Z481,(R Z5070 u124 124),Z481,Z481⟩,⟨(R u91 Z1421 91),(R Z7074 u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2547,Z3575⟩,⟨⟨Z676,(R (R Z6077 u46 46) u110 110),Z676,Z676⟩,⟨(R u91 Z1591 91),(R Z7403 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2777 u22 22) u38 38),Z3840⟩,⟨⟨Z931,Z6562,Z931,Z931⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2977 121),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4328 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R Z6666 u46 46) u110 110),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u101 Z1901 101),(R u57 Z3112 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4584,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1324,(R (R Z6911 u46 46) u110 110),Z1324,Z1324⟩,(R u108 Z2253 108),Z3390⟩,⟨⟨(R u27 Z522 27),Z5163,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,Z7180,Z1506,Z1506⟩,Z2584,Z3651⟩,⟨⟨(R u47 Z731 47),Z6204,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7522,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2829,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z6749 u80 80),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u47 (R u37 Z1972 37) 47),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u72 Z334 72),(R Z4664 u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1371 27),Z6956,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u47 (R u37 Z2291 37) 47),Z3447⟩,⟨⟨Z582,(R Z5443 u22 22),Z582,Z582⟩,⟨Z1537,Z7246,Z1537,Z1537⟩,Z2646,Z3713⟩,⟨⟨(R Z799 u8 8),(R (R (R Z6325 u46 46) u80 80) u110 110),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1765,(R (R Z7721 u46 46) u110 110),Z1765,Z1765⟩,(R u57 Z2916 57),Z4128⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4456 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1163 21),(R Z6791 u80 80),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u57 Z2067 57),(R u128 Z3293 128)⟩,⟨⟨(R u65 Z434 65),(R Z4716 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1393 91),(R (R Z7024 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2406 47),Z3519⟩,⟨⟨(R Z643 u5 5),Z5994,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1559 27),(R (R Z7314 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 (R u21 Z2719 21) 37),Z3813⟩,⟨⟨(R Z906 u22 22),(R (R Z6509 u46 46) u110 110),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z7840 u46 46) u110 110),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2943 121),(R Z4176 u120 120)⟩⟩,⟨⟨⟨Z139,Z4520,Z139,Z139⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z6857 u46 46) u110 110),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,Z2152,Z3341⟩,⟨⟨Z485,Z5079,Z485,Z485⟩,⟨(R u91 Z1428 91),Z7085,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2561,Z3603⟩,⟨⟨Z683,Z6102,Z683,Z683⟩,⟨(R u91 Z1598 91),(R Z7434 u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2796,Z3859⟩,⟨⟨Z935,Z6572,Z935,Z935⟩,(R u116 Z1863 116),(R u121 Z2981 121),(R Z4256 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z6589,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1889 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z163 u8 8),Z4536,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1254,(R Z6886 u80 80),Z1254,Z1254⟩,(R Z2168 u110 110),Z3372⟩,⟨⟨Z501,(R Z5095 u22 22),Z501,Z501⟩,⟨Z1470,(R (R Z7131 u46 46) u110 110),Z1470,Z1470⟩,(R u116 Z2570 116),Z3617⟩,⟨⟨Z705,(R (R Z6145 u46 46) u110 110),Z705,Z705⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7450 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R Z2803 u120 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4346 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1026 88),Z6721,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u101 Z1935 101),(R u121 Z3136 121)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4612 u124 124),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1347,(R (R Z6926 u46 46) u110 110),Z1347,Z1347⟩,(R u108 Z2262 108),Z3415⟩,⟨⟨(R u91 Z550 91),Z5177,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1516,(R Z7194 u80 80),Z1516,Z1516⟩,Z2606,Z3666⟩,⟨⟨Z764,Z6238,Z764,Z764⟩,⟨Z1712,(R (R Z7533 u46 46) u110 110),Z1712,Z1712⟩,(R Z2854 u120 120),Z4080⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4416,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),Z6756,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u101 Z1996 101),(R u128 Z3197 128)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4684 u124 124),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1381 91),Z6992,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2325 u110 110) u111 111),Z3488⟩,⟨⟨(R u108 Z600 108),Z5923,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1543,Z7255,Z1543,Z1543⟩,(R (R (R u116 Z2694 116) u120 120) u124 124),Z3763⟩,⟨⟨(R u1 Z840 1),(R Z6339 u80 80),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1812,(R (R Z7742 u46 46) u110 110),Z1812,Z1812⟩,(R u57 Z2929 57),Z4140⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4476,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1180 88),Z6804,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u121 Z2096 121),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z459,(R Z4953 u22 22),Z459,Z459⟩,⟨(R u27 Z1398 27),(R (R Z7047 u46 46) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),Z3539⟩,⟨⟨Z668,(R (R Z6006 u46 46) u110 110),Z668,Z668⟩,⟨(R u27 Z1570 27),(R (R Z7364 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2738 101),Z3826⟩,⟨⟨Z920,Z6536,Z920,Z920⟩,(R u116 Z1850 116),(R u57 Z2949 57),(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4300 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R (R Z6608 u46 46) u110 110),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1893 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z176,Z4552,Z176,Z176⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6893,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2194 u44 44),Z3378⟩,⟨⟨Z507,Z5117,Z507,Z507⟩,⟨Z1496,Z7142,Z1496,Z1496⟩,Z2577,Z3633⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6174 u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u88 Z1643 88),(R (R (R Z7462 u46 46) u80 80) u110 110),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2808,Z3874⟩⟩,⟨⟨⟨Z35,(R (R Z4360 u22 22) u124 124),Z35,Z35⟩,⟨(R u116 Z1030 116),Z6729,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u37 Z1959 37),(R u121 Z3144 121)⟩,⟨⟨Z290,Z4628,Z290,Z290⟩,⟨Z1354,(R Z6937 u80 80),Z1354,Z1354⟩,(R (R u108 Z2272 108) u124 124),Z3425⟩,⟨⟨Z560,(R Z5231 u120 120),Z560,Z560⟩,⟨Z1528,Z7205,Z1528,Z1528⟩,(R u116 Z2621 116),Z3690⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z6269 u46 46) u110 110),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1737 u38 38),(R (R Z7555 u46 46) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2862,Z4100⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z6779 u80 80),Z1140,Z1140⟩,Z2028,Z3211⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4692,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1385 91),Z6999,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u47 Z2388 47),Z3495⟩,⟨⟨(R Z612 u80 80),Z5966,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1547,Z7270,Z1547,Z1547⟩,(R (R (R u116 Z2699 116) u120 120) u124 124),Z3780⟩,⟨⟨(R u65 Z866 65),Z6371,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,(R (R Z7770 u46 46) u110 110),Z1817,Z1817⟩,(R u121 Z2933 121),Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4492,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1184 88),Z6840,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2137,Z3319⟩,⟨⟨Z475,(R Z5058 u22 22),Z475,Z475⟩,⟨(R u27 Z1402 27),(R Z7068 u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2529 121),Z3570⟩,⟨⟨Z672,Z6030,Z672,Z672⟩,⟨(R u91 Z1585 91),(R (R Z7385 u46 46) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2755,Z3833⟩,⟨⟨Z928,(R (R Z6546 u46 46) u110 110),Z928,Z928⟩,(R u108 Z1855 108),(R u57 Z2953 57),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R (R Z6663 u46 46) u110 110),Z989,Z989⟩,(R u101 Z1897 101),Z3105⟩,⟨⟨(R u72 Z186 72),Z4572,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6903,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2211,Z3385⟩,⟨⟨Z511,Z5136,Z511,Z511⟩,⟨Z1501,(R (R Z7161 u46 46) u110 110),Z1501,Z1501⟩,(R u116 Z2581 116),Z3642⟩,⟨⟨Z726,Z6196,Z726,Z726⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7477 u46 46) u80 80) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2821,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4376,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6739,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u47 (R u37 Z1969 37) 47),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4648,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1358,Z6949,Z1358,Z1358⟩,Z2276,Z3443⟩,⟨⟨Z576,(R Z5432 u22 22),Z576,Z576⟩,⟨Z1534,Z7238,Z1534,Z1534⟩,(R u116 Z2630 116),Z3707⟩,⟨⟨Z787,(R Z6317 u80 80),Z787,Z787⟩,⟨Z1761,(R (R Z7699 u46 46) u110 110),Z1761,Z1761⟩,(R (R (R Z2884 u24 24) u52 52) u64 64),Z4116⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4446,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1160 21),(R Z6785 u80 80),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u72 Z2055 72),(R u128 Z3241 128)⟩,⟨⟨(R u1 Z417 1),Z4708,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),Z7007,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 Z2401 47),Z3512⟩,⟨⟨(R Z639 u5 5),Z5986,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1552,(R Z7297 u80 80),Z1552,Z1552⟩,(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨⟨Z898,Z6393,Z898,Z898⟩,⟨Z1825,(R (R Z7785 u46 46) u110 110),Z1825,Z1825⟩,(R u121 Z2940 121),Z4166⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4508,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z6850 u46 46) u110 110),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R (R Z2143 u44 44) u46 46),Z3327⟩,⟨⟨Z482,Z5072,Z482,Z482⟩,⟨(R u91 Z1422 91),(R (R (R Z7076 u46 46) u80 80) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2551,Z3579⟩,⟨⟨Z677,(R (R Z6078 u46 46) u110 110),Z677,Z677⟩,⟨(R u91 Z1592 91),(R (R (R Z7405 u46 46) u80 80) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2778 u22 22) u38 38),Z3841⟩,⟨⟨Z932,Z6564,Z932,Z932⟩,(R u108 Z1859 108),(R u121 Z2978 121),(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4332 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z6667 u46 46) u110 110),Z1018,Z1018⟩,(R u101 Z1903 101),(R u57 Z3116 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4588,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1329,Z6914,Z1329,Z1329⟩,(R u108 Z2254 108),Z3403⟩,⟨⟨(R u27 Z528 27),Z5165,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1507,(R (R Z7182 u46 46) u110 110),Z1507,Z1507⟩,Z2586,Z3653⟩,⟨⟨(R u47 Z733 47),(R (R Z6209 u46 46) u110 110),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7523,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2832,Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4400,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6750,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u47 (R u37 Z1973 37) 47),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z352,Z4668,Z352,Z352⟩,⟨(R u27 Z1377 27),Z6957,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2294 37),Z3469⟩,⟨⟨(R Z588 u44 44),(R Z5452 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1538,Z7248,Z1538,Z1538⟩,(R u116 Z2676 116),Z3719⟩,⟨⟨(R Z801 u8 8),(R (R (R Z6326 u46 46) u80 80) u110 110),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1786,Z7733,Z1786,Z1786⟩,(R u57 Z2918 57),(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4460 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1164 21),Z6796,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u57 Z2070 57),(R u128 Z3294 128)⟩,⟨⟨(R u65 Z437 65),(R Z4720 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z7025 u46 46) u110 110),Z1394,Z1394⟩,(R u47 Z2407 47),Z3521⟩,⟨⟨Z647,Z5996,Z647,Z647⟩,⟨(R u27 Z1560 27),(R (R Z7347 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨⟨(R Z908 u22 22),(R (R Z6510 u46 46) u110 110),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u108 Z1846 108),(R u121 Z2945 121),(R Z4178 u124 124)⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨(R u88 (R u72 Z1239 72) 88),Z6860,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u108 Z2157 108),Z3351⟩,⟨⟨Z488,Z5080,Z488,Z488⟩,⟨(R Z1446 u124 124),Z7087,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R Z2562 u52 52),Z3613⟩,⟨⟨Z685,(R Z6110 u80 80),Z685,Z685⟩,⟨Z1606,(R (R (R Z7438 u46 46) u80 80) u110 110),Z1606,Z1606⟩,Z2797,Z3860⟩,⟨⟨Z936,(R (R Z6577 u46 46) u110 110),Z936,Z936⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2982 121),Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4280,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R (R Z6605 u46 46) u110 110),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1890 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z164 u8 8),(R Z4540 u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6887,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2170,Z3373⟩,⟨⟨Z502,(R (R Z5098 u22 22) u120 120),Z502,Z502⟩,⟨Z1483,Z7135,Z1483,Z1483⟩,(R u116 Z2571 116),Z3619⟩,⟨⟨Z714,(R (R Z6146 u46 46) u110 110),Z714,Z714⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z7451 u80 80),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R Z2805 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4348 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1027 88),Z6722,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4616,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1349,(R Z6932 u80 80),Z1349,Z1349⟩,(R u108 Z2264 108),Z3417⟩,⟨⟨(R u91 Z554 91),(R Z5191 u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,(R (R (R Z7196 u46 46) u80 80) u110 110),Z1519,Z1519⟩,Z2613,Z3668⟩,⟨⟨(R Z771 u80 80),Z6250,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1726,(R (R Z7540 u46 46) u110 110),Z1726,Z1726⟩,(R Z2855 u120 120),Z4084⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4420,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1136 88),(R (R Z6758 u46 46) u110 110),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u101 Z1997 101),(R u128 Z3199 128)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4686,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u91 Z1382 91),Z6993,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u47 Z2383 47),Z3489⟩,⟨⟨(R u108 Z606 108),(R (R Z5930 u46 46) u110 110),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1544,Z7257,Z1544,Z1544⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3773⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6341 u80 80),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1813,Z7745,Z1813,Z1813⟩,(R u121 Z2930 121),Z4144⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4480,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1181 88),Z6829,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2112,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z463,(R (R Z4963 u22 22) u124 124),Z463,Z463⟩,⟨(R u27 Z1399 27),Z7050,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2493 57),Z3564⟩,⟨⟨Z669,(R (R Z6007 u46 46) u110 110),Z669,Z669⟩,⟨(R u27 Z1571 27),(R (R Z7371 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2740 101),Z3828⟩,⟨⟨Z922,Z6538,Z922,Z922⟩,(R u116 (R u108 Z1852 108) 116),(R u57 Z2950 57),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4304 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z6624,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1894 101),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u72 Z179 72),Z4556,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6895 u46 46) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2198 108),Z3380⟩,⟨⟨Z508,Z5125,Z508,Z508⟩,⟨(R Z1498 u85 85),(R (R Z7146 u46 46) u110 110),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2578 116),Z3635⟩,⟨⟨(R Z722 u110 110),Z6178,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u128 (R u88 Z1647 88) 128),(R Z7465 u80 80),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,Z2811,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4364 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1031 116),(R Z6733 u80 80),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u47 (R u37 Z1960 37) 47),(R u121 Z3149 121)⟩,⟨⟨Z298,Z4632,Z298,Z298⟩,⟨Z1355,(R Z6938 u80 80),Z1355,Z1355⟩,(R (R u108 Z2273 108) u124 124),Z3432⟩,⟨⟨Z565,Z5234,Z565,Z565⟩,⟨Z1529,Z7207,Z1529,Z1529⟩,(R u116 Z2623 116),Z3691⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6270 u46 46) u110 110),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1758,Z7688,Z1758,Z1758⟩,(R (R Z2880 u52 52) u64 64),Z4104⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4436,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R Z6782 u80 80),Z1141,Z1141⟩,(R (R Z2033 u8 8) u38 38),(R u47 Z3225 47)⟩,⟨⟨Z406,(R Z4696 u120 120),Z406,Z406⟩,⟨(R u91 Z1387 91),Z7001,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u47 Z2389 47),Z3508⟩,⟨⟨Z618,(R Z5969 u80 80),Z618,Z618⟩,⟨Z1548,(R (R Z7280 u46 46) u110 110),Z1548,Z1548⟩,Z2700,Z3782⟩,⟨⟨(R Z878 u85 85),(R (R Z6377 u46 46) u110 110),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1818,Z7773,Z1818,Z1818⟩,(R u121 Z2934 121),Z4154⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z6842 u46 46) u110 110),Z1193,Z1193⟩,(R (R Z2138 u44 44) u46 46),Z3321⟩,⟨⟨Z478,Z5065,Z478,Z478⟩,⟨(R u27 Z1403 27),(R Z7072 u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2537,Z3572⟩,⟨⟨Z673,Z6064,Z673,Z673⟩,⟨(R u91 Z1586 91),(R (R Z7386 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2764,Z3835⟩,⟨⟨Z929,(R (R Z6548 u46 46) u110 110),Z929,Z929⟩,(R u116 Z1856 116),(R u57 Z2954 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4320 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z6664 u46 46) u110 110),Z1003,Z1003⟩,(R u101 Z1898 101),(R u57 Z3106 57)⟩,⟨⟨Z191,(R Z4576 u120 120),Z191,Z191⟩,⟨Z1307,Z6907,Z1307,Z1307⟩,(R Z2222 u111 111),Z3386⟩,⟨⟨Z512,Z5146,Z512,Z512⟩,⟨Z1503,Z7170,Z1503,Z1503⟩,(R u116 Z2582 116),Z3644⟩,⟨⟨(R u47 Z728 47),Z6202,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7512,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2824,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4380,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z6740,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u37 Z1970 37),(R Z3180 u64 64)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4652,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1367 27),Z6951,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u47 (R u37 Z2287 37) 47),Z3445⟩,⟨⟨Z577,(R Z5437 u22 22),Z577,Z577⟩,⟨Z1535,Z7239,Z1535,Z1535⟩,Z2632,Z3708⟩,⟨⟨Z789,(R Z6319 u80 80),Z789,Z789⟩,⟨Z1762,(R (R Z7706 u46 46) u110 110),Z1762,Z1762⟩,(R (R (R Z2885 u24 24) u52 52) u64 64),Z4124⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨(R u21 Z1161 21),(R (R (R Z6787 u46 46) u80 80) u110 110),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R Z2058 u120 120),(R u128 Z3246 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4710 u120 120) u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1391 91),(R (R Z7010 u46 46) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u47 Z2403 47),Z3515⟩,⟨⟨(R Z640 u5 5),Z5990,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1554 27),(R Z7299 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2714 37),Z3789⟩,⟨⟨(R Z904 u22 22),Z6494,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1831,(R (R Z7805 u46 46) u110 110),Z1831,Z1831⟩,(R u121 Z2941 121),Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1232 88),Z6853,(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u108 Z2145 108),Z3337⟩,⟨⟨Z483,(R Z5073 u22 22),Z483,Z483⟩,⟨(R u91 Z1423 91),(R Z7079 u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2558,Z3589⟩,⟨⟨Z679,(R (R Z6079 u46 46) u110 110),Z679,Z679⟩,⟨(R u91 Z1596 91),(R Z7408 u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2779 u22 22) u38 38),Z3854⟩,⟨⟨Z933,Z6570,Z933,Z933⟩,(R u116 Z1860 116),(R u121 Z2979 121),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4336 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1019 116),(R (R Z6668 u46 46) u110 110),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1904 101),(R u57 Z3123 57)⟩,⟨⟨Z247,Z4596,Z247,Z247⟩,⟨Z1330,Z6915,Z1330,Z1330⟩,(R u108 Z2256 108),Z3410⟩,⟨⟨Z534,(R Z5169 u124 124),Z534,Z534⟩,⟨Z1510,Z7186,Z1510,Z1510⟩,Z2587,Z3660⟩,⟨⟨(R u47 Z734 47),(R (R Z6210 u46 46) u110 110),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7525 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2849,(R Z4064 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4404,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),Z6753,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u37 Z1974 37),(R u128 Z3186 128)⟩,⟨⟨(R u72 Z380 72),Z4672,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1378 91),Z6982,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2296 37),Z3470⟩,⟨⟨(R Z589 u44 44),(R Z5462 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1539,Z7249,Z1539,Z1539⟩,(R u116 Z2677 116),Z3750⟩,⟨⟨(R Z802 u8 8),(R (R (R Z6327 u46 46) u80 80) u110 110),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1787,(R (R Z7735 u46 46) u110 110),Z1787,Z1787⟩,(R u57 Z2923 57),(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z6797,Z1167,Z1167⟩,(R u57 Z2074 57),(R u128 Z3300 128)⟩,⟨⟨(R u65 Z443 65),(R Z4724 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),Z7034,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2435,Z3524⟩,⟨⟨Z656,Z5998,Z656,Z656⟩,⟨(R u27 Z1564 27),Z7354,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2729 101),Z3817⟩,⟨⟨(R Z909 u22 22),(R (R Z6511 u46 46) u110 110),(R Z909 u22 22),(R Z909 u22 22)⟩,(R u116 Z1847 116),Z2946,(R Z4180 u124 124)⟩⟩,⟨⟨⟨Z149,Z4528,Z149,Z149⟩,⟨(R u88 (R u72 Z1241 72) 88),Z6861,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R u108 Z2158 108),Z3352⟩,⟨⟨Z497,Z5081,Z497,Z497⟩,⟨Z1447,(R (R Z7089 u46 46) u110 110),Z1447,Z1447⟩,(R Z2563 u52 52),Z3614⟩,⟨⟨Z688,Z6114,Z688,Z688⟩,⟨Z1618,(R Z7444 u80 80),Z1618,Z1618⟩,(R Z2800 u120 120),Z3861⟩,⟨⟨(R u27 Z938 27),(R (R Z6578 u46 46) u110 110),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u37 Z1879 37),Z2999,Z4264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23554 ok23554)
