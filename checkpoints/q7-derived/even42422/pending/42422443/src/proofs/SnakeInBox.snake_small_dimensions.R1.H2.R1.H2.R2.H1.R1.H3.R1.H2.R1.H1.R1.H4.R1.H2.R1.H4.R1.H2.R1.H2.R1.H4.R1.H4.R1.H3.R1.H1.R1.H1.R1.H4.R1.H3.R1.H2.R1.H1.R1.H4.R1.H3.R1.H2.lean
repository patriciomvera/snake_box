import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s21090 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135043458626453624) (lf 155655) (lf 155655)) (node (lf 1941677) (lf 806241099852414990) (lf 1941677) (lf 1941677)) (lf 7449731087) (lf 8523833403)) (node (node (lf 927828394321764486) (lf 136355549151352) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1532083) (lf 129750358917200) (lf 1532083) (lf 1532083)) (lf 69275675705422) (lf 3440955)) (node (node (lf 10738704538) (lf 1026922980091658298) (lf 10738704538) (lf 10738704538)) (node (lf 12550840477) (lf 891797397205205018) (lf 12550840477) (lf 12550840477)) (lf 16175112393) (lf 900827138058944536)) (node (node (lf 450384154677518370) (lf 9298167915131978907694) (lf 450384154677518370) (lf 450384154677518370)) (lf 55531042054213) (lf 8855513644349823500462) (lf 1008913530995081268))) (node (node (node (lf 873787397950718084) (lf 109961632940104) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318524477583) (lf 1112496870838009888) (lf 97318524477583) (lf 97318524477583)) (lf 696389) (lf 139105000128748)) (node (node (lf 679955) (lf 6862999526919656341528) (lf 679955) (lf 679955)) (node (lf 2023609) (lf 693629114774667272) (lf 2023609) (lf 2023609)) (lf 7181475939) (lf 3375461)) (node (node (lf 855771900802154638) (lf 1008923974744932438) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1135012671697354924) (lf 8707755003485306273824) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 7315742819) (lf 125357413072996)) (node (node (lf 6912532515) (lf 1117024661869101120) (lf 6912532515) (lf 6912532515)) (lf 8486466157489772093634) (lf 2023635) (lf 1008913531800387648))) (node (node (node (lf 10134610055) (lf 131952670801960) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 135800692539428) (lf 35737416605737) (lf 35737416605737)) (lf 15101255881) (lf 70926889590881)) (node (node (lf 5838725143) (lf 774711505353801768) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 882780299124572168) (lf 4362543145) (lf 4362543145)) (lf 15369789605) (lf 3449251)) (node (node (lf 106113677910161) (lf 1080958479843557416) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 8707755005684329529380) (lf 12953575583) (lf 12953575583)) (lf 68726792429613) (lf 878300894658461736)) (node (node (lf 89462576903014139050622984) (lf 9150621006130030886998) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1646791) (lf 7852564565) (lf 963886881576763476))) (node (node (node (lf 92919001391241) (lf 1116998270368809024) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833297) (lf 135802840023108) (lf 132503030833297) (lf 132503030833297)) (lf 1008923978503880856) (lf 3457321)) (node (node (lf 101715631349897) (lf 810743600907714606) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405299277976) (lf 792711605111881742) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 13208400242012120989734) (lf 107215269789760)) (node (node (lf 1335331) (lf 9297942734051098345516) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 891820483728162884) (lf 12953575601) (lf 12953575601)) (lf 1957999) (lf 1026927928967725100)) (node (node (lf 12550791341) (lf 806241099449761800) (lf 12550791341) (lf 12550791341)) (lf 1794243) (lf 974935) (lf 131956429316192)))) (node (node (node (node (lf 548883) (lf 756688309945958424) (lf 548883) (lf 548883)) (node (lf 15906218149) (lf 78073312182286) (lf 15906218149) (lf 15906218149)) (lf 53331750412361) (lf 16980598971)) (node (node (lf 88520417992841) (lf 1144050654458658936) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639461) (lf 130849870561360) (lf 3825639461) (lf 3825639461)) (lf 794705) (lf 3440961)) (node (node (lf 18144022421519) (lf 900825489059938368) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980074653) (lf 7231862355198526914592) (lf 16980074653) (lf 16980074653)) (lf 16712081609) (lf 131954482806808)) (node (node (lf 99517145063557) (lf 9371846808334429126708) (lf 99517145063557) (lf 99517145063557)) (lf 125908377247941) (lf 16175194349) (lf 1135014320561684532))) (node (node (node (lf 107763146489989) (lf 125354795728996) (lf 107763146489989) (lf 107763146489989)) (node (lf 131403519221903) (lf 87968916832288) (lf 131403519221903) (lf 131403519221903)) (lf 134154714497220) (lf 8658083903)) (node (node (lf 945853788618670227) (lf 9371846792941266337816) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564839) (lf 8707583853505326350344) (lf 1564839) (lf 1564839)) (lf 8634112179769926238370) (lf 3408231)) (node (node (lf 53330676293663) (lf 1135030261869674592) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135012671294636188) (lf 87969520812064) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 13355992209000642732130) (lf 138551552606332)) (node (node (lf 15503532199) (lf 9372062987713613070400) (lf 15503532199) (lf 15503532199)) (lf 8486466157489704943750) (lf 1859795) (lf 1116999922857476160))) (node (node (node (lf 13356032135) (lf 1008900884195442732) (lf 13356032135) (lf 13356032135)) (node (lf 35187660800044) (lf 1112496871911751728) (lf 35187660800044) (lf 35187660800044)) (lf 16711868569) (lf 3514795)) (node (node (lf 14429659287) (lf 864783497901375528) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 891787501600555016) (lf 8120639529) (lf 8120639529)) (lf 15906676933) (lf 3375485)) (node (node (lf 123705863938201) (lf 9298023796645367906344) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 90168544067620) (lf 17114325179) (lf 17114325179)) (lf 68177036607532) (lf 963877533915988008)) (node (node (lf 11342766245) (lf 1135039062526099552) (lf 11342766245) (lf 11342766245)) (lf 13490495625) (lf 16712114405) (lf 131955624009812))) (node (node (node (lf 7379454313395251101828) (lf 1144024266179592264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607889) (lf 107764153057348) (lf 132504104607889) (lf 132504104607889)) (lf 1117015867118911640) (lf 3457327)) (node (node (lf 828750302635278472) (lf 1035923582276649006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414197357163462682) (lf 891790796914212878) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 15503777959) (lf 125357412974692)) (node (node (lf 1351843) (lf 9298023798844391161900) (lf 1351843) (lf 1351843)) (node (lf 12953526433) (lf 107760730112068) (lf 12953526433) (lf 12953526433)) (lf 69826438291503) (lf 1144021519279570988)) (node (node (lf 128655344107682) (lf 891787497708085256) (lf 128655344107682) (lf 128655344107682)) (lf 15906480325) (lf 2023639) (lf 1035953271707844708)))) (node (node (node (node (lf 1335429) (lf 1143997877900525592) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 98415821193230) (lf 61026184060943) (lf 61026184060943)) (lf 6443114568) (lf 9372081034554964132026)) (node (node (lf 87970662170760) (lf 810733705034629144) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416622757) (lf 16576938064) (lf 12416622757) (lf 12416622757)) (lf 6510223393) (lf 3408201)) (node (node (lf 88521357615247) (lf 1135012669683630144) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953428125) (lf 7305703374689027883040) (lf 12953428125) (lf 12953428125)) (lf 1117024664420122824) (lf 107212988186654)) (node (node (lf 8412526040113757855906) (lf 9298185936127558189114) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412634141899923931268) (lf 132507124990128) (lf 1008913531397734458))) (node (node (node (lf 1543626759) (lf 138548935262332) (lf 1543626759) (lf 1543626759)) (node (lf 16040452239) (lf 1062937480976498720) (lf 16040452239) (lf 16040452239)) (lf 12618104419007622332438) (lf 140204511772862)) (node (node (lf 3489857554) (lf 9372080980121890029592) (lf 3489857554) (lf 3489857554)) (node (lf 2023591) (lf 738665111048454152) (lf 2023591) (lf 2023591)) (lf 64328745918501) (lf 3482023)) (node (node (lf 52780853370910) (lf 1117019161895043174) (lf 52780853370910) (lf 52780853370910)) (node (lf 8523358271) (lf 7231916400593078714404) (lf 8523358271) (lf 8523358271)) (lf 1941739) (lf 963877533244899358)) (node (node (lf 1384489) (lf 1080987069293789256) (lf 1384489) (lf 1384489)) (lf 44535120453641) (lf 2007157) (lf 963880284506996808))) (node (node (node (lf 21991843241990) (lf 131953073455150) (lf 21991843241990) (lf 21991843241990)) (node (lf 106114751783081) (lf 135801497845808) (lf 106114751783081) (lf 106114751783081)) (lf 16711852233) (lf 3424537)) (node (node (lf 7895918115861830975622) (lf 1116985077034582056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1062924287440945160) (lf 12416622745) (lf 12416622745)) (lf 15369543845) (lf 107212585435160)) (node (node (lf 106113677861009) (lf 1080987067146305576) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 8781532981377116962864) (lf 1581121) (lf 1581121)) (lf 139104396091565) (lf 1116999921246863400)) (node (node (lf 11879653541) (lf 9372081019704308629600) (lf 11879653541) (lf 11879653541)) (lf 7114178626) (lf 16980549845) (lf 1008923977362178134))) (node (node (node (lf 1171471) (lf 1026943870007279712) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497320592) (lf 135802974240838) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 786516) (lf 3359031)) (node (node (lf 3892535314) (lf 1144009973333737518) (lf 3892535314) (lf 3892535314)) (node (lf 2056379) (lf 1071934784022380558) (lf 2056379) (lf 2056379)) (lf 15504023753) (lf 136352529252472)) (node (node (lf 1351717) (lf 1144046258291195948) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1071965570347958342) (lf 565315) (lf 565315)) (lf 567514582789767214) (lf 1008913530592428078)) (node (node (lf 59926672416805) (lf 98415418146824) (lf 59926672416805) (lf 59926672416805)) (lf 663631) (lf 1693419988264583224) (lf 1144039662764933220)))) (node (node (node (node (lf 1597575) (lf 95667981778990) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 84670381948954) (lf 11879702695) (lf 11879702695)) (lf 14295916691) (lf 8658067565)) (node (node (lf 96767761850504) (lf 1035913686403563544) (lf 96767761850504) (lf 96767761850504)) (node (lf 1515699) (lf 130853897240686) (lf 1515699) (lf 1515699)) (lf 8657838113) (lf 3408215)) (node (node (lf 87421577519247) (lf 131954818383944) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980025517) (lf 882793493264105504) (lf 16980025517) (lf 16980025517)) (lf 1117024664419893416) (lf 107215269888064)) (node (node (lf 8412526040113757855876) (lf 1080987068756918336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 3763523143490488295490) (lf 2023669) (lf 1135014320964337722))) (node (node (node (lf 9597689991) (lf 131951999713310) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 882803944261713956) (lf 1450033) (lf 1450033)) (lf 1108003719927611542) (lf 70927023841345)) (node (node (lf 1237015) (lf 963857192145567774) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 7305703361494888349704) (lf 4362543157) (lf 4362543157)) (lf 13134604257418382426148) (lf 3473779)) (node (node (lf 123705863954589) (lf 1135043456009207928) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 882795692287361060) (lf 4228243487) (lf 4228243487)) (lf 1925347) (lf 1116999920575774750)) (node (node (lf 31339370061861) (lf 9371981927318366765128) (lf 31339370061861) (lf 31339370061861)) (lf 1477224663142137864) (lf 8121131061) (lf 131954818703432))) (node (node (node (lf 84122371432583) (lf 1008908580776837178) (lf 84122371432583) (lf 84122371432583)) (node (lf 132504104607919) (lf 1112497972765573188) (lf 132504104607919) (lf 132504104607919)) (lf 15101141145) (lf 3359011)) (node (node (lf 10330428900450345598984) (lf 954857689472204844) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711688377) (lf 7305631307199385174030) (lf 16711688377) (lf 16711688377)) (lf 9003074083391570215076) (lf 107213659177000)) (node (node (lf 7084274890716363292816) (lf 1135039058768003112) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862469153) (lf 891809491833110576) (lf 70922862469153) (lf 70922862469153)) (lf 8855504637150434525356) (lf 878307491996762156)) (node (node (lf 12416589993) (lf 9372081032898448162936) (lf 12416589993) (lf 12416589993)) (lf 1925325) (lf 16443416757) (lf 1135024766928781398))) (node (node (node (lf 96216999387271) (lf 1144037460319125600) (lf 96216999387271) (lf 96216999387271)) (node (lf 483379) (lf 108863664685126) (lf 483379) (lf 483379)) (lf 8523620439) (lf 3506487)) (node (node (lf 981886983952629915) (lf 1116991674104348724) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953542829) (lf 738675006653104154) (lf 12953542829) (lf 12953542829)) (lf 16175128745) (lf 878294296514854936)) (node (node (lf 55528357437477) (lf 9297969756748374245422) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 1071986461069115472) (lf 1630403) (lf 1630403)) (lf 140203907735727) (lf 1116999921649516590)) (node (node (lf 1450157) (lf 1071955126732570632) (lf 1450157) (lf 1450157)) (lf 7449731143) (lf 2056315) (lf 1144040762276560998))))) (node (node (node (node (node (lf 286727) (lf 1144050657881211000) (lf 286727) (lf 286727)) (node (lf 11879686309) (lf 882803942785318926) (lf 11879686309) (lf 11879686309)) (lf 16040714439) (lf 17114833147)) (node (node (lf 927837190414786694) (lf 138554572406908) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466531) (lf 135805524607056) (lf 1466531) (lf 1466531)) (lf 52782330134558) (lf 3473723)) (node (node (lf 1302559) (lf 1035930179346415674) (lf 1302559) (lf 1302559)) (node (lf 16980074677) (lf 1062934181703188506) (lf 16980074677) (lf 16980074677)) (lf 16175112361) (lf 954870333587488792)) (node (node (lf 450388552992489509) (lf 9298276001523035996206) (lf 450388552992489509) (lf 450388552992489509)) (lf 46184320770114) (lf 9372026984762365821102) (lf 1026927929504596020))) (node (node (node (lf 11074084997) (lf 116558702706772) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 891811143248035872) (lf 131403519221927) (lf 131403519221927)) (lf 958549) (lf 2089087)) (node (node (lf 10403111059) (lf 8265006119719660945432) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 6051252706886319079432) (lf 1564851) (lf 1564851)) (lf 6778806307) (lf 3391845)) (node (node (lf 1318945) (lf 1144031963566293078) (lf 1318945) (lf 1318945)) (node (lf 1135012671697354908) (lf 891800695740088352) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 8255283307) (lf 16107405379)) (node (node (lf 6912598055) (lf 1135039060378615872) (lf 6912598055) (lf 6912598055)) (lf 7896134315035445444742) (lf 2056419) (lf 1026927930309902400))) (node (node (node (lf 11208351879) (lf 1144006673993547816) (lf 11208351879) (lf 11208351879)) (node (lf 288257317273960488) (lf 1062947929356861476) (lf 288257317273960488) (lf 288257317273960488)) (lf 16711950551) (lf 70926889590849)) (node (node (lf 10268893331) (lf 783718704608559144) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 882780302345797640) (lf 4362543129) (lf 4362543129)) (lf 130307497681093) (lf 3473785)) (node (node (lf 123705863954577) (lf 9297969753449839362088) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 891802894763343908) (lf 17114341567) (lf 17114341567)) (lf 68177036656740) (lf 878307491728326696)) (node (node (lf 10920724719606218145828) (lf 1080989269927690336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13490512009) (lf 7852564533) (lf 1008922877850550356))) (node (node (node (lf 110511187435657) (lf 1135012668878323776) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751733905) (lf 1062957276212330564) (lf 106114751733905) (lf 106114751733905)) (lf 1117015867253227672) (lf 3522857)) (node (node (lf 10805780617) (lf 837765198671986734) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 7305793436785970806798) (lf 1531963) (lf 1531963)) (lf 16040911075) (lf 109964250185800)) (node (node (lf 2617548835) (lf 1080962878158569516) (lf 2617548835) (lf 2617548835)) (node (lf 12953575585) (lf 891820486949388356) (lf 12953575585) (lf 12953575585)) (lf 69826438324327) (lf 131954482970668)) (node (node (lf 102266259734690) (lf 882780298319126536) (lf 102266259734690) (lf 102266259734690)) (lf 1925315) (lf 2040055) (lf 1117015865977405536)))) (node (node (node (node (lf 36286165565446) (lf 774702708455473176) (lf 36286165565446) (lf 36286165565446)) (node (lf 1433647) (lf 135799216144398) (lf 1433647) (lf 1433647)) (lf 52781994590280) (lf 17114816747)) (node (node (lf 97316511015049) (lf 1144052853481914492) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864357) (lf 135805658841168) (lf 64325255864357) (lf 64325255864357)) (lf 1056865) (lf 3522881)) (node (node (lf 2214846479) (lf 963875883843240000) (lf 2214846479) (lf 2214846479)) (node (lf 12953493677) (lf 738678305187987488) (lf 12953493677) (lf 12953493677)) (lf 16712081577) (lf 1116999920173121560)) (node (node (lf 125906229469349) (lf 8265096207105371308084) (lf 125906229469349) (lf 125906229469349)) (lf 125908377182341) (lf 132507192107185) (lf 1144021519816441908))) (node (node (node (lf 1105927) (lf 126454307356774) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 135800424103968) (lf 11745419407) (lf 11745419407)) (lf 1761367) (lf 140204578824383)) (node (node (lf 5704458259) (lf 1080987066072563736) (lf 5704458259) (lf 5704458259)) (node (lf 1564823) (lf 720650715760164872) (lf 1564823) (lf 1564823)) (lf 1876069) (lf 3457383)) (node (node (lf 53330676293657) (lf 1144037461124431968) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 8781713116566119088160) (lf 4362592315) (lf 4362592315)) (lf 16040960235) (lf 139651064234110)) (node (node (lf 11745419399) (lf 9372081002112122585152) (lf 11745419399) (lf 11745419399)) (lf 1646665) (lf 1859763) (lf 1135014321366990912))) (node (node (node (lf 7305658333200028598407) (lf 1026915282704957484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35187660783656) (lf 891811144321777712) (lf 35187660783656) (lf 35187660783656)) (lf 15101239497) (lf 3547567)) (node (node (lf 14429642899) (lf 1008898685977493544) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 1062924286098538504) (lf 8120639513) (lf 8120639513)) (lf 15906676901) (lf 3416479)) (node (node (lf 106113677893777) (lf 9371810772940340330536) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 7305793455477668479024) (lf 12819226783) (lf 12819226783)) (lf 139104127639781) (lf 1008913530189774888)) (node (node (lf 11879653543) (lf 1144046261780856928) (lf 11879653543) (lf 11879653543)) (lf 13490495625) (lf 16712114389) (lf 1117009268907638868))) (node (node (node (lf 7379454317793297612932) (lf 1008923973939626070) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7084346957107568115856) (lf 108857020432435) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14698569883) (lf 3391797)) (node (node (lf 1269787) (lf 131953073553454) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 8707754993589701623822) (lf 1564859) (lf 1564859)) (lf 9076870067985174806694) (lf 126456924602470)) (node (node (lf 15235063971) (lf 9371810775139363586092) (lf 15235063971) (lf 15235063971)) (node (lf 12953460897) (lf 1062957272789778500) (lf 12953460897) (lf 12953460897)) (lf 567514583058399310) (lf 878307492130979886)) (node (node (lf 128655344124066) (lf 891811141637423112) (lf 128655344124066) (lf 128655344124066)) (lf 15839371460) (lf 2039929) (lf 131956697751652)))) (node (node (node (node (lf 1597573) (lf 86871888756766) (lf 1597573) (lf 1597573)) (node (lf 11142112670088899641358) (lf 806232304564568090) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 5839167571) (lf 2072701)) (node (node (lf 96766755192968) (lf 837755302798901272) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098979476296319140) (lf 1071986465699643500) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8657838113) (lf 3457353)) (node (node (lf 105014166282395) (lf 1144019868938387520) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123821) (lf 792721500716531744) (lf 16980123821) (lf 16980123821)) (lf 1117024664420122792) (lf 107213659275304)) (node (node (lf 8412490009117514285188) (lf 8265042170506912530496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670170696942895236) (lf 1007733) (lf 1026927929907249210))) (node (node (node (lf 2617368583) (lf 139648446890110) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 1071955128343183392) (lf 131403384938639) (lf 131403384938639)) (lf 14430134471) (lf 140204243271870)) (node (node (lf 5637341202) (lf 810734804814692382) (lf 5637341202) (lf 5637341202)) (node (lf 2023575) (lf 8781388844198808289288) (lf 2023575) (lf 2023575)) (lf 59930162274341) (lf 3359091)) (node (node (lf 52780853370904) (lf 136355549249656) (lf 52780853370904) (lf 52780853370904)) (node (lf 4228341807) (lf 7305703376888051138596) (lf 4228341807) (lf 4228341807)) (lf 16040943843) (lf 1008913529518686238)) (node (node (lf 26940786663461) (lf 9298167929425630068808) (lf 26940786663461) (lf 26940786663461)) (lf 44535120437257) (lf 8389599349) (lf 1008916280780783688))) (node (node (node (lf 39584029286406) (lf 1008905282241953844) (lf 39584029286406) (lf 39584029286406)) (node (lf 97318524493969) (lf 1062947930162167856) (lf 97318524493969) (lf 97318524493969)) (lf 14295834777) (lf 3473689)) (node (node (lf 1253401) (lf 1134999475544096808) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1071931486695702536) (lf 16711622837) (lf 16711622837)) (lf 134706081079493) (lf 10470162499)) (node (node (lf 123705863905425) (lf 9150593959243499175976) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862583857) (lf 891809488611885104) (lf 70922862583857) (lf 70922862583857)) (lf 139104127590573) (lf 1135014319756378152)) (node (node (lf 101716168319113) (lf 1135043461646352504) (lf 101716168319113) (lf 101716168319113)) (lf 1695949) (lf 16980549813) (lf 1026938375871692886))) (node (node (node (lf 42882966872070) (lf 131956428898400) (lf 42882966872070) (lf 42882966872070)) (node (lf 8855301943827497287824) (lf 1062958375723958342) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1015904) (lf 3408183)) (node (node (lf 102815008776339) (lf 837768497206870068) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325083) (lf 78073916162062) (lf 12819325083) (lf 12819325083)) (lf 15504023721) (lf 138551552508028)) (node (node (lf 29139809902627) (lf 9298276000423524368428) (lf 29139809902627) (lf 29139809902627)) (node (lf 581699) (lf 108860241739846) (lf 581699) (lf 581699)) (lf 140203907735787) (lf 1026927929101942830)) (node (node (lf 7315267629) (lf 74774777298952) (lf 7315267629) (lf 7315267629)) (lf 7449747535) (lf 1693423836756623416) (lf 131956831969382)))) (node (node (node (node (lf 1335443) (lf 98966516662324) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 1062947928685772826) (lf 12819243183) (lf 12819243183)) (lf 14430134419) (lf 14020102025499227619436)) (node (node (lf 1204243) (lf 131951865561112) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 6051171642093026263048) (lf 1564857) (lf 1564857)) (lf 70925010214945) (lf 3473751)) (node (node (lf 105014032031887) (lf 1135017067730141256) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980025501) (lf 8707745996286051516448) (lf 16980025501) (lf 16980025501)) (lf 1117024664285675688) (lf 109964250284104)) (node (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (lf 3173191301036161646598) (lf 2056437) (lf 900827140743299136))) (node (node (node (lf 10134560903) (lf 1144001176435408926) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 1112496871106445348) (lf 26941189365801) (lf 26941189365801)) (lf 15101255893) (lf 70927023808609)) (node (node (lf 2080579607) (lf 1008893188419354654) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 792708306576998408) (lf 3825639465) (lf 3825639465)) (lf 13134604253569890156580) (lf 3539315)) (node (node (lf 88521357598865) (lf 1144050655263965304) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 8707745998485074772004) (lf 8523341855) (lf 8523341855)) (lf 2056427) (lf 1135014319085289502)) (node (node (lf 26940786647049) (lf 1144046260170244168) (lf 26940786647049) (lf 26940786647049)) (lf 13490512069) (lf 8389566565) (lf 1117002671837872200))) (node (node (node (lf 92918464454791) (lf 900825488254632000) (lf 92918464454791) (lf 92918464454791)) (node (lf 132503030849681) (lf 107757508788275) (lf 132503030849681) (lf 132503030849681)) (lf 16711950489) (lf 3391779)) (node (node (lf 88520954929289) (lf 1116987276057837612) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416524441) (lf 720654011073822734) (lf 12416524441) (lf 12416524441)) (lf 1892455) (lf 107213927612460)) (node (node (lf 8264866511433774596240) (lf 9298275998224501112872) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11806208975238511067168) (lf 1062946276331094064) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9298240007368015970476) (lf 900827139401121836)) (node (node (lf 11879653513) (lf 98418102820912) (lf 11879653513) (lf 11879653513)) (lf 1695939) (lf 991351) (lf 1144031966183538774))) (node (node (node (lf 96217938927759) (lf 131956697333860) (lf 96217938927759) (lf 96217938927759)) (node (lf 417827) (lf 135802974634054) (lf 417827) (lf 417827)) (lf 6510272543) (lf 3522871)) (node (node (lf 981886983818403986) (lf 864793393506025530) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953542813) (lf 792718202181648410) (lf 12953542813) (lf 12953542813)) (lf 16711999689) (lf 878296495538143256)) (node (node (lf 55528894308389) (lf 9150422825756193669166) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 129750962896976) (lf 1728707) (lf 1728707)) (lf 140203773452463) (lf 1135014320159031342)) (node (node (lf 15906250925) (lf 98415418540040) (lf 15906250925) (lf 15906250925)) (lf 5302181903) (lf 8523849851) (lf 136355549569144))))) (node (node (node (node (node (lf 548871) (lf 1144052856904466556) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 891811142040076302) (lf 130304007577765) (lf 130304007577765)) (lf 13893165199) (lf 16980599019)) (node (node (lf 927837191354318991) (lf 139654084034686) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466515) (lf 130849266335795) (lf 1466515) (lf 1466515)) (lf 69275675639838) (lf 3375425)) (node (node (lf 18144022454287) (lf 1116994972639232058) (lf 18144022454287) (lf 18144022454287)) (node (lf 12550774941) (lf 1071941381092147226) (lf 12550774941) (lf 12550774941)) (lf 16711983305) (lf 1008913529116033048)) (node (node (lf 99517145063587) (lf 1080969475765305396) (lf 99517145063587) (lf 99517145063587)) (lf 54980413792322) (lf 9372026984762097385646) (lf 131954483036212))) (node (node (node (lf 13221568645) (lf 117658214334550) (lf 13221568645) (lf 13221568645)) (node (lf 105015240155279) (lf 87966299349024) (lf 105015240155279) (lf 105015240155279)) (lf 14295916741) (lf 8658083951)) (node (node (lf 14161207443) (lf 9298023787849274884120) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 7231844327605877866504) (lf 1466535) (lf 1466535)) (lf 7181492323) (lf 3457381)) (node (node (lf 35736342749209) (lf 131956428996704) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671697289372) (lf 1062937480238071840) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 7449960547) (lf 16107724956)) (node (node (lf 11342766243) (lf 1144046259633373248) (lf 11342766243) (lf 11342766243)) (lf 8486430125394151096454) (lf 2056403) (lf 1035935129564659776))) (node (node (node (lf 13355835527) (lf 864785696119324716) (lf 13355835527) (lf 13355835527)) (node (lf 288257317273960488) (lf 1071955128611618852) (lf 288257317273960488) (lf 288257317273960488)) (lf 15101255833) (lf 70926889394241)) (node (node (lf 10671562903) (lf 810740302372831272) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 891787498379329544) (lf 8120705081) (lf 8120705081)) (lf 130307497681061) (lf 3506553)) (node (node (lf 123708011454623) (lf 8265006128515753967656) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 1062939679261327396) (lf 12819325103) (lf 12819325103)) (lf 59930498072620) (lf 900827139132686376)) (node (node (lf 10920724715757726105608) (lf 9298194964217533874272) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13490512009) (lf 7852433461) (lf 1026937276360065108))) (node (node (node (lf 6198790635083801870468) (lf 1144019868133081152) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607913) (lf 1071964475467087940) (lf 132504104607913) (lf 132504104607913)) (lf 1117010369560772760) (lf 3408175)) (node (node (lf 12416458905) (lf 900815593455288366) (lf 12416458905) (lf 12416458905)) (node (lf 1414197357364863026) (lf 882783597659455502) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 16040911047) (lf 116561319952468)) (node (node (lf 10699552943005363372067) (lf 1080969475228434476) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115691323553) (lf 1062957271447371844) (lf 106115691323553) (lf 106115691323553)) (lf 61030076833839) (lf 1116999921515298860)) (node (node (lf 128654538801314) (lf 882803942382665736) (lf 128654538801314) (lf 128654538801314)) (lf 1925339) (lf 2089207) (lf 1135030264486920288)))) (node (node (node (node (lf 1106053) (lf 864774701003046936) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 1062947927880466446) (lf 26941189316623) (lf 26941189316623)) (lf 5436457032) (lf 17114816731)) (node (node (lf 97317584773263) (lf 711654513232298008) (lf 97317584773263) (lf 97317584773263)) (node (lf 7852171301) (lf 12013535312) (lf 7852171301) (lf 7852171301)) (lf 794657) (lf 3547567)) (node (node (lf 2080595983) (lf 131954281513024) (lf 2080595983) (lf 2080595983)) (node (lf 12953493661) (lf 8707601881097975398432) (lf 12953493661) (lf 12953493661)) (lf 16174882985) (lf 1135014318682636312)) (node (node (lf 125906229436549) (lf 1080987067951611956) (lf 125906229436549) (lf 125906229436549)) (lf 8412670172896167502018) (lf 16175194289) (lf 900827140340645946))) (node (node (node (lf 1006706695) (lf 16107405456) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 1062937480237834272) (lf 16040452263) (lf 16040452263)) (lf 5839151175) (lf 140204511772910)) (node (node (lf 5704687635) (lf 9298167903037351002136) (lf 5704687635) (lf 5704687635)) (node (lf 2023615) (lf 7231862342004387381256) (lf 2023615) (lf 2023615)) (lf 59930162520133) (lf 3539303)) (node (node (lf 35186586927128) (lf 1035953269090599012) (lf 35186586927128) (lf 35186586927128)) (node (lf 4362592303) (lf 1062937481580478496) (lf 4362592303) (lf 4362592303)) (lf 15906726115) (lf 878294296917508126)) (node (node (lf 15503581351) (lf 9371900862525073948744) (lf 15503581351) (lf 15503581351)) (lf 44535120453701) (lf 1728691) (lf 1144021520621748288))) (node (node (node (lf 1122313) (lf 131952939237420) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 1112497971423395888) (lf 106114751783085) (lf 106114751783085)) (lf 16711950549) (lf 3383707)) (node (node (lf 14429708439) (lf 1035920283741765672) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1071931485487497224) (lf 12953526453) (lf 12953526453)) (lf 16443547845) (lf 3539325)) (node (node (lf 123705863938193) (lf 9371846801737359360040) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 882802289357127728) (lf 17114325167) (lf 17114325167)) (lf 139104396091621) (lf 1026927928699289640)) (node (node (lf 11342766217) (lf 9298276029010826690656) (lf 11342766217) (lf 11342766217)) (lf 1646729) (lf 16712114357) (lf 1135023667417153620))) (node (node (node (lf 7379454317793767399558) (lf 131955757809750) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855301943827497320616) (lf 108863664291910) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16846119067) (lf 3473717)) (node (node (lf 2013487122) (lf 1116988375569465390) (lf 2013487122) (lf 2013487122)) (node (lf 12819325083) (lf 891790800135438350) (lf 12819325083) (lf 12819325083)) (lf 16175128805) (lf 16107307075)) (node (node (lf 1368227) (lf 9371846803936382615596) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 1071964472044535876) (lf 106115288670369) (lf 106115288670369)) (lf 499957839600140334) (lf 900827139535339566)) (node (node (lf 1417261) (lf 1112497968739041288) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 1693423836756623476) (lf 1117018065000661092)))) (node (node (node (node (lf 1204359) (lf 92369446895656) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 806241100657721370) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 387355753012805650) (lf 8389615725)) (node (node (lf 96767761850510) (lf 864776900563173400) (lf 96767761850510) (lf 96767761850510)) (node (lf 466983) (lf 1112519965682810988) (lf 466983) (lf 466983)) (lf 8657838161) (lf 3490121)) (node (node (lf 88521357582479) (lf 1008916278163537992) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123805) (lf 8707655924293503942688) (lf 16980123805) (lf 16980123805)) (lf 1080990369708572840) (lf 107213927710764)) (node (node (lf 8412526037914533249156) (lf 9298059838636526469184) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1630279) (lf 958563) (lf 131954483085370))) (node (node (node (lf 4764852231) (lf 963857191340261406) (lf 4764852231) (lf 4764852231)) (node (lf 131404458745999) (lf 98417029152800) (lf 131404458745999) (lf 131404458745999)) (lf 14430134423) (lf 70927023841401)) (node (node (lf 5637570578) (lf 837756402578964510) (lf 5637570578) (lf 5637570578)) (node (lf 9076653869361316282518) (lf 738665114269679624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 64328208785445) (lf 3391859)) (node (node (lf 88521357631633) (lf 138554572505212) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228341791) (lf 792723699739787300) (lf 4228341791) (lf 4228341791)) (lf 16846282987) (lf 1026927928028200990)) (node (node (lf 22542605918217) (lf 9371954905720602493000) (lf 22542605918217) (lf 22542605918217)) (lf 1477224663142154308) (lf 8121131109) (lf 1026930679290298440))) (node (node (node (lf 39585103028230) (lf 131953476108340) (lf 39585103028230) (lf 39585103028230)) (node (lf 132503030849705) (lf 1071955129416925232) (lf 132503030849705) (lf 132503030849705)) (lf 16711852185) (lf 3490073)) (node (node (lf 1677910025) (lf 1144006674798854184) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 693632413309550606) (lf 12953526441) (lf 12953526441)) (lf 134706081079461) (lf 13087506576)) (node (node (lf 123708011454617) (lf 9298167911833444024360) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862583841) (lf 8707755012281399296048) (lf 70922862583841) (lf 70922862583841)) (lf 9298240007368016167116) (lf 1144021519011135528)) (node (node (lf 12416524453) (lf 1144050660901109880) (lf 12416524453) (lf 12416524453)) (lf 1679555) (lf 16443547861) (lf 131955758227542))) (node (node (node (lf 42884040613894) (lf 1117015862554853472) (lf 42884040613894) (lf 42884040613894)) (node (lf 1466419) (lf 1112518863621029958) (lf 1466419) (lf 1466419)) (lf 1015892) (lf 3424567)) (node (node (lf 837756402579759250) (lf 1026919681556774964) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 1062927585975828494) (lf 16845856923) (lf 16845856923)) (lf 16712081639) (lf 139651064135806)) (node (node (lf 55528894275619) (lf 9372062976718496792620) (lf 55528894275619) (lf 55528894275619)) (node (lf 680003) (lf 1062958372301406278) (lf 680003) (lf 680003)) (lf 140203907735783) (lf 1035935128356700206)) (node (node (lf 7315234853) (lf 135798813491208) (lf 7315234853) (lf 7315234853)) (lf 5436465167) (lf 2040053) (lf 1117019164512288870)))) (node (node (node (node (lf 1597587) (lf 102265051545658) (lf 1597587) (lf 1597587)) (node (lf 11879702671) (lf 806241101060374560) (lf 11879702671) (lf 11879702671)) (lf 1744981) (lf 16980599021)) (node (node (lf 188435) (lf 1116978479696379928) (lf 188435) (lf 188435)) (node (lf 1515687) (lf 639585919246123016) (lf 1515687) (lf 1515687)) (lf 1843360) (lf 3490135)) (node (node (lf 7010483411371519295630) (lf 1144024266984898632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16979959965) (lf 882793496485330976) (lf 16979959965) (lf 16979959965)) (lf 1925227) (lf 116561320050772)) (node (node (lf 3154452519) (lf 9298167925027583557696) (lf 3154452519) (lf 3154452519)) (lf 3763487111394867298310) (lf 2007251) (lf 954870336271843392))) (node (node (node (lf 11208302727) (lf 774711504548495400) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 891811143516471332) (lf 35737416622125) (lf 35737416622125)) (lf 16711868629) (lf 70927023808577)) (node (node (lf 1677910023) (lf 1035914786183626782) (lf 1677910023) (lf 1677910023)) (node (lf 3825639449) (lf 8707655911099364409352) (lf 3825639449) (lf 3825639449)) (lf 15906676963) (lf 3375481)) (node (node (lf 106113677910169) (lf 1144052854287220860) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 882795695508586532) (lf 12953575611) (lf 12953575611)) (lf 1941613) (lf 1144021518340046878)) (node (node (lf 31338833158153) (lf 9372081006510169096264) (lf 31338833158153) (lf 31338833158153)) (lf 13490512069) (lf 8389566549) (lf 1135017070347386952))) (node (node (node (lf 84122371432581) (lf 1008911879311720512) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751766673) (lf 107764152664132) (lf 106114751766673) (lf 106114751766673)) (lf 16711753881) (lf 3375401)) (node (node (lf 10805780631) (lf 1135001674567352364) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 8707583856803861233678) (lf 16711622825) (lf 16711622825)) (lf 13208400242012121219110) (lf 107214061830190)) (node (node (lf 8265006124671624773784) (lf 9372062974519473537064) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806492703664705568816) (lf 1071953475720052784) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 9298226494919463764140) (lf 954870334929666092)) (node (node (lf 12416524425) (lf 806222407751811080) (lf 12416524425) (lf 12416524425)) (lf 1794255) (lf 1040503) (lf 1026943873429831776))) (node (node (node (lf 113811198713999) (lf 1144039659342381156) (lf 113811198713999) (lf 113811198713999)) (node (lf 417811) (lf 129749620490291) (lf 417811) (lf 417811)) (lf 8523620383) (lf 3359035)) (node (node (lf 981886983952621714) (lf 900822190525055034) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980123835) (lf 882790194729222170) (lf 16980123835) (lf 16980123835)) (lf 16711999657) (lf 878297595049787416)) (node (node (lf 55528894341157) (lf 9371846805035894243374) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 130850474541136) (lf 1859779) (lf 1859779)) (lf 9372026984762366017742) (lf 900827139937992756)) (node (node (lf 1417381) (lf 806232303759261710) (lf 1417381) (lf 1417381)) (lf 909391) (lf 8389615723) (lf 138554572824700))))) (node (node (node (node (node (lf 286739) (lf 85772108693528) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 98415820800014) (lf 15906250925) (lf 15906250925)) (lf 16040714383) (lf 16980599003)) (node (node (lf 927837191354310790) (lf 1135043455203901560) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 130853897093200) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3408193)) (node (node (lf 2214846491) (lf 1135009371148746810) (lf 2214846491) (lf 2214846491)) (node (lf 16980074669) (lf 84670985928730) (lf 16980074669) (lf 16980074669)) (lf 16711983273) (lf 1026927927625547800)) (node (node (lf 99517413531813) (lf 9298023803242437673012) (lf 99517413531813) (lf 99517413531813)) (lf 54981219098690) (lf 9372022478413690945710) (lf 1116999922052169780))) (node (node (node (lf 13221798021) (lf 123155772473440) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 98417028759584) (lf 131404458762415) (lf 131404458762415)) (lf 16443416773) (lf 70927023726655)) (node (node (lf 14161240211) (lf 9371810764144247308312) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 720650712538939400) (lf 1466519) (lf 1466519)) (lf 15504023779) (lf 3359079)) (node (node (lf 53328528793625) (lf 1117015863360159840) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135009372759752860) (lf 1071944679627030560) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 8255299691) (lf 136352529350776)) (node (node (lf 11745435815) (lf 9298276011418640646208) (lf 11745435815) (lf 11745435815)) (lf 8486466154191170060422) (lf 2056371) (lf 131954483134528))) (node (node (node (lf 13355901063) (lf 954857688666898476) (lf 13355901063) (lf 13355901063)) (node (lf 26941122248744) (lf 882803945067020336) (lf 26941122248744) (lf 26941122248744)) (lf 14430052505) (lf 70926620958785)) (node (node (lf 10268893319) (lf 837761900137103400) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 8781541966586139164680) (lf 3825541145) (lf 3825541145)) (lf 16443613413) (lf 3539321)) (node (node (lf 88521223381137) (lf 1080969474959999016) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325087) (lf 1071946878650286116) (lf 12819325087) (lf 12819325087)) (lf 68177036656684) (lf 954870334661230632)) (node (node (lf 10920724719606218145800) (lf 1117024664016584800) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1646789) (lf 16980582645) (lf 1035944475614822484))) (node (node (node (lf 7379382255801213173892) (lf 131954818285640) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030800529) (lf 1112519962998456388) (lf 132503030800529) (lf 132503030800529)) (lf 1117015867253129368) (lf 3440943)) (node (node (lf 12416393353) (lf 1026916383021891630) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751532957909018) (lf 882783600880680974) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040911015) (lf 123158389719136)) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 12953526449) (lf 1071964470836330564) (lf 12953526449) (lf 12953526449)) (lf 69826438324271) (lf 1135014320024813612)) (node (node (lf 128655344124076) (lf 1112496869227397128) (lf 128655344124076) (lf 128655344124076)) (lf 1053962173398220994) (lf 2023655) (lf 1144037463741677664)))) (node (node (node (node (lf 1204357) (lf 1008889889079164952) (lf 1204357) (lf 1204357)) (node (lf 34637904994319) (lf 1071955127135223822) (lf 34637904994319) (lf 34637904994319)) (lf 6443114574) (lf 17114816699)) (node (node (lf 97317584773257) (lf 783712107270357016) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716797751741530148) (lf 8590909520) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 8657838161) (lf 3375433)) (node (node (lf 2080563215) (lf 1116998271174115392) (lf 2080563215) (lf 2080563215)) (node (lf 16980123829) (lf 7231916398394055458848) (lf 16980123829) (lf 16980123829)) (lf 16711753897) (lf 1144021517937393688)) (node (node (lf 6641602578041397330052) (lf 1080987068354265146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7822338331541218279556) (lf 16175177905) (lf 954870335869190202))) (node (node (node (lf 4764803079) (lf 136349912006776) (lf 4764803079) (lf 4764803079)) (node (lf 12819226767) (lf 1062947929088426016) (lf 12819226767) (lf 12819226767)) (lf 5839052823) (lf 1148555360443678910)) (node (node (lf 5704687641) (lf 9371954879332323426328) (lf 5704687641) (lf 5704687641)) (node (lf 1368215) (lf 7305649318299359805448) (lf 1368215) (lf 1368215)) (lf 55531981545509) (lf 3441003)) (node (node (lf 52778772971544) (lf 1135032460892930148) (lf 52778772971544) (lf 52778772971544)) (node (lf 4362592287) (lf 1071944680835235872) (lf 4362592287) (lf 4362592287)) (lf 16846266603) (lf 954870333990141982)) (node (node (lf 8486285992611741450374) (lf 9371909869724328706120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 40136939708425) (lf 9224480056518695862450) (lf 954873085252239432))) (node (node (node (lf 40134926082057) (lf 1144008873016803372) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524526737) (lf 98418102501424) (lf 97318524526737) (lf 97318524526737)) (lf 15101239449) (lf 3375385)) (node (node (lf 14429642887) (lf 131952670900264) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 74775381278728) (lf 12416622761) (lf 12416622761)) (lf 16443547813) (lf 3383707)) (node (node (lf 123708011454621) (lf 8265096200508301541416) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 8707746005082144538672) (lf 17114325151) (lf 17114325151)) (lf 132507057823917) (lf 131954482937896)) (node (node (lf 97318121808009) (lf 9372063005305799114848) (lf 97318121808009) (lf 97318121808009)) (lf 876623) (lf 16980549861) (lf 1144030866671910996))) (node (node (node (lf 7379454317793767399556) (lf 1144031962760986710) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855234388183685070992) (lf 108859637760070) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8389402709) (lf 3522869)) (node (node (lf 3892559899) (lf 1135002774078980142) (lf 3892559899) (lf 3892559899)) (node (lf 1532059) (lf 1062927584633421838) (lf 1532059) (lf 1532059)) (lf 16711999717) (lf 16107724944)) (node (node (lf 1859747) (lf 1080987067414741036) (lf 1859747) (lf 1859747)) (node (lf 869299194036617376) (lf 1062958370958999622) (lf 869299194036617376) (lf 869299194036617376)) (lf 567514583058202670) (lf 954870335063883822)) (node (node (lf 3288703013) (lf 74772159815688) (lf 3288703013) (lf 3288703013)) (lf 5436465223) (lf 13872528070710259515448) (lf 1135032463510175844)))) (node (node (node (node (lf 1335431) (lf 94568470151212) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 98416626106394) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430150867) (lf 8658067573)) (node (node (lf 792721505079378056) (lf 1008892088639291416) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 93696104730989123072213014) (lf 129754385612908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510223393) (lf 3539273)) (node (node (lf 105014166282383) (lf 1035937875927810120) (lf 105014166282383) (lf 105014166282383)) (node (lf 12148121757) (lf 8781442900588476366880) (lf 12148121757) (lf 12148121757)) (lf 1117019166727536808) (lf 107214464581684)) (node (node (lf 8412526040113556504708) (lf 9371846814931498893376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630687899719) (lf 111830139851395718072385586) (lf 1116999922454822970))) (node (node (node (lf 4765048839) (lf 1008893187614048286) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 806241101328810020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14430036119) (lf 70927023841377)) (node (node (lf 5637570584) (lf 864778000343236638) (lf 5637570584) (lf 5637570584)) (node (lf 1515577) (lf 7231916385199915925512) (lf 1515577) (lf 1515577)) (lf 13134604257418382426180) (lf 3424627)) (node (node (lf 106113677910173) (lf 139654084132990) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 7305793448880598712356) (lf 8523341883) (lf 8523341883)) (lf 1958123) (lf 131954482855966)) (node (node (lf 26940786663433) (lf 9371972920119112007752) (lf 26940786663433) (lf 26940786663433)) (lf 1477224663142154248) (lf 8121131093) (lf 1035937878545055816))) (node (node (node (lf 39585103151113) (lf 1144013271063314484) (lf 39585103151113) (lf 39585103151113)) (node (lf 106114751783057) (lf 98418102894640) (lf 106114751783057) (lf 106114751783057)) (lf 16711950537) (lf 3522841)) (node (node (lf 2214797321) (lf 837764099160358956) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 7231844330904412749838) (lf 12953526425) (lf 12953526425)) (lf 130307497435301) (lf 107212988088350)) (node (node (lf 123708011454609) (lf 9371954888128416448552) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862534689) (lf 8781541988576371720240) (lf 70922862534689) (lf 70922862534689)) (lf 9298240007368016167084) (lf 878300894926897196)) (node (node (lf 11342749833) (lf 1144052859924365436) (lf 11342749833) (lf 11342749833)) (lf 1794253) (lf 16443547829) (lf 1117010368419266646))) (node (node (node (lf 42884040736783) (lf 1135030261064368224) (lf 42884040736783) (lf 42884040736783)) (node (lf 434227) (lf 1071965574978715718) (lf 434227) (lf 434227)) (lf 8322285652) (lf 3473719)) (node (node (lf 981871590655615122) (lf 1035926880811532340) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953542837) (lf 720660608143589402) (lf 12953542837) (lf 12953542837)) (lf 16175128777) (lf 107212853936152)) (node (node (lf 29140078370853) (lf 9372080991117006307372) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1071965571556163654) (lf 1614019) (lf 1614019)) (lf 132507192058031) (lf 131954482987054)) (node (node (lf 11879686309) (lf 1062947927477813256) (lf 11879686309) (lf 11879686309)) (lf 647239) (lf 2039993) (lf 1135033563021803622)))) (node (node (node (node (lf 1597603) (lf 105563586428992) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 882803943993278496) (lf 16040468655) (lf 16040468655)) (lf 696403) (lf 16980549869)) (node (node (lf 221203) (lf 1134992878205894680) (lf 221203) (lf 221203)) (node (lf 1515671) (lf 8781289765007005958152) (lf 1515671) (lf 1515671)) (lf 6913040483) (lf 3514795)) (node (node (lf 855771900802187414) (lf 1135023664799907924) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 864793395117523100) (lf 891800692518862880) (lf 864793395117523100) (lf 864793395117523100)) (lf 7449976939) (lf 123158389817440)) (node (node (lf 6912548903) (lf 9371954901322555981888) (lf 6912548903) (lf 6912548903)) (lf 3763523143490421145606) (lf 2007219) (lf 963877535526600768))) (node (node (node (lf 13355786375) (lf 864783497096069160) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 98417297195044) (lf 35737416622121) (lf 35737416622121)) (lf 14430150809) (lf 70927023611969)) (node (node (lf 5838675991) (lf 1144001177240715294) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 8781442887394336833544) (lf 8120639541) (lf 8120639541)) (lf 15369789637) (lf 3408249)) (node (node (lf 123705863954585) (lf 9371846796239801221150) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 891802891542118436) (lf 12953575599) (lf 12953575599)) (lf 68726792478821) (lf 878296496611885096)) (node (node (lf 31339370061833) (lf 9298167937122211463254) (lf 31339370061833) (lf 31339370061833)) (lf 110514274869385) (lf 8389566517) (lf 1144024269602144328))) (node (node (node (lf 92918464454789) (lf 131954281414720) (lf 92918464454789) (lf 92918464454789)) (node (lf 132504104607917) (lf 107760126132292) (lf 132504104607917) (lf 132504104607917)) (lf 1117015867253227720) (lf 3408169)) (node (node (lf 10268893321) (lf 1144008873822109740) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 738668409583337486) (lf 16711622809) (lf 16711622809)) (lf 13208400238163494748198) (lf 107214464483380)) (node (node (lf 8265006124671624741008) (lf 9372080988917983051816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11806492703664705568800) (lf 96765613834288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9298240007367613317292) (lf 1008913530458210348)) (node (node (lf 6789194545579406164104) (lf 806232303356608520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1925327) (lf 974951) (lf 1035951072684589152))) (node (node (node (lf 783713206245908614) (lf 131956831551590) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482931) (lf 129754385449040) (lf 1482931) (lf 1482931)) (lf 8523538463) (lf 3391803)) (node (node (lf 10805813403) (lf 1008908581582143546) (lf 10805813403) (lf 10805813403)) (node (lf 12550840493) (lf 891797393983979546) (lf 12550840493) (lf 12550840493)) (lf 16712081637) (lf 878307490654584856)) (node (node (lf 234211372563734562) (lf 9150593962542034059310) (lf 234211372563734562) (lf 234211372563734562)) (lf 1613893) (lf 9372026984762366017710) (lf 954870335466537012)) (node (node (lf 15906218149) (lf 806234502782550030) (lf 15906218149) (lf 15906218149)) (lf 647183) (lf 8389615675) (lf 139654084452478))))))
set_option maxRecDepth 524288 in
private def p21090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18642a44cb1992232be29f8474995b2f842c343a189ca0e82655c391071e10942ea84bf0b5d32a61058074994f0f2c0334ca5807e0082651c1e5194305840054c9f81c601b264ec64901b1326e20e838e993300b45d74c8382d6320a0dec597037a19ea64bc405008a082c0434c95841631da649c01103c932462108386991f107c21680a108290026076800907a1323604f80f09917100c644c4e50b01321e0168072990b100c1d14c838982138c2544c81811a08a4203808482eb05d40054c7f880a01146004c7d880a01140434c7b89ce06ba61ec1d700d530e61088b989827147c108856e98070f041d24be589ca0e925dac405008a02025bfc02d00e91b3e01f837918251b2e17186c1880e30e235dc03917691ae61f78c648d6f16e45f246b58bbe2dfa26fc5df09bd13862ef84e089bb177c26e46b186e20e0a1c3c371070d0e161b883848be7176c2f945ef8bb617ba2f8c5db0be110c62f08430873f0dcc1cf42e984f20ba21ccc37307310e761b9839c851f09dc147439b86e60e6a1aec32b06b91a7e2038c3c8d1b100c60146638d1a198a32bc68d0cad19e636086788ce71b04339469d8d3e1a7234ac69f0d291a9635886a48d271ac434946af8d961ad232dc6cb0cb51a8e36586a28cff1b2c33f41658d9e05922cbc6bb0b2d19e635b85968cef1ae42cb45298d5e14a214bc679052d19d633b82968ce719d414b46598ce60a5a0b2c65902c9196e32d816497330fec5cc4c79804a0e425fdc37717f52f0e2f28bc297fb0ddc5fe4bb98bca2ee21d4c37907510e861bc83a097030de45c0462f8bca18ba1c7c377071d18ce2f2863281530a140544b898bce2e22275c5e709d52e1e2e18b86874f0de41d343a386f20e8a254c37d09510e361bb838c87270ddc1c9439186ee0e425cec403173910e62f4843898bf101c62f4bc183fe2f024e0c5db13812e9e0468045080a2e9a63bc1f7177d31d60fb819298e707440c94c138046304a638c1f7032131be25f84cd0b5d05ce0b980b098db101c1148580981f101c607406f811e0f340374c6b806a0dcc029805500e601d41cd80bf067219be0ce866e98d300ec634422786ca089c1394c69807a0ad2337c05500a60b1c3374667852e19d4360866704292f165e281c298cf0eb42064c6587621032631c48f081d01be07181db00db01b4006806e98c314dc10f81e497430a5c2cb8ba10ce506660ea82b483230664008819098bf010c119808298bb046415a4c3387ee30ca62dc1dd056919ee14b868d0cf530be29c8c2e98b30ad4021822b010d129e28d8519094e13aa62bc02303ae066262ac377004e0e42629c0d700a531463068b9092b7256c4aa863b12bd313e11782b4989b08c45c64c4b893211ca624c2310a6e0792623c53b0b5d31160b481e8988714dc0f346b58d6a165a620c017032530e61188537187130fe2558544987b08c46114c3b8a6a14cc2d74c3983d6005c0434c3786ee00941e48390986b005c0f54c3387e20ff45b84c3187e20ffc5744c2f82de07aa388c71102821c62616c37d0b5d30ae0b481e29853035c0284c27891611ca612c0170105308e29b8582984314dc0f5801f07cd307e0428087183b00e404c4c1b846214dc5df4c19807202240404c178a6e07aa60ac3cf0a8d304e0b4802098230234607c22901053036012806a981700fc1df83a4981316bc1788610980f07f40b48192980b0a141418020980713941de83a4980308c40414bff822a045c15a4b7f833e2dfa208c49708212ff601383928c5b17943164be18bca0d245f04bfb804a0f241c94bf98a16119a173c27905cd2fde08680ec97eb0aac1b74bf3813e03b2366c5df16fd1a2e345868d0d9919f6367867c897b12f42d746318bca18c4155843897e3038c0334bef81c605725f6c34106dd2f962ed82bf17c92e7e1a685808cdf070c14b8b9f0cb9192e325866e97d71794301862c8ce30a5c2f886710d9e1af2330c6b10cc12fa633086b10d852f9e16485db04ee16e40bb8be58be20a3c5f1c66b0d7d1ace1a1836e8d131a2406c46518d821942355c6b10d55193632686b30b2d19ae365866a97c3183c3184bdf8c9a19c414b46a78d9e1a9a5eec297173e193a344c6510d821a22329c2c7038e036433086b10ca52f6e27382b497b3175c1494bd78d0a0d6a111c5e5069a18c431985a704460ad25eac3cd17a7038c0354bd1875a27aa32ac18f09b119263248654979f2ac41d68aac979b0a042f2860f0b5d0a4e13f829297970ccc5e4c5ff05c92f1e0bc81c2978b1a9c367865c9787180c3174bc18a622efe0b481e4977b059c0d74bbb9342274c31c89d497730d0c31843a586f20e92334c6b10cd12ede0f78246976b0204041806900ce03341a582db171d2ece10f858097630dc4259838485db0bb408980f4975f084403a4bad83762eae1d78ba9805e01525d3c21d01052e9600b801103b601a25d1c2d706dd1a662cb869917431b2c35a4b9f8d9e19c25cec01f002e13941d24b9b81ae04ba5ccc03500e92e5e0eb8068972b180c5c840db81b60ad25c9c32b05cb09e41724b918bca18c25c7c5e703520ad25c6c407010d2e2e2f2857b171306b42754b8785722e1613b817d051d2e0e0ec81cb056927062ef85e1138125ee195832d12f52e0602383a886bb0ae41ae4b7f893e13722f6c5db0bd9) (ReplayFast.packedGroup 6 0xfa41d584c9072138ae29881e49a970ffc6a54e23804a0efc1c74d4383da07922c2c3ff00e515fe2c283df0afd2f8e7118be31a8531de3198be106860c92345c21f18ed0cc62fd868b066138a62da8d6f859217ba344c0bb05861a246b74e27809e071a712c19d03851a2e345861a9c4716e41474e21869a18ca70fc2970c92181a70ec66b051d386e1a68b9483170b3c2eb818b0525386601880330ce533de1fd8cf69c2f1b9c0104e15835a08da0e9c0230522074c0c74e13848e0b04124406580ce14340324e1183da306a707c2b5189e0bac0f14e0d837607bc1254da79b4e12da705c045004138260cb8503031d32b66568c169b470ffc6d14e07892e103a702c5790b2130a60dd8c289013035c4044e03880a01145da83a31c03040c21584829bff0abc0ef4dfd81ae015a6fdc5370b0d37462488dd09bf307740364ddd96ca0fc46ee840e9bef0fd42074df5811e327a6f9c03f00d137766ee8b649be30d0c3194c41801a31026f7c3f9073931d60118c749bdb00fc1d24deb890e057a6f4c3f518c5379e24d840e9bcb04140774de381fa006c0f14de197fe01fa6efc211048d377624a8b6a9bb707f45df4dd9808a330226ac2090a6236f2262c4d5098a16ba6ebc3030321375604381430105374e2448dd187e2103a6e7c3f1081935961eb8d649b9b00941c94dcb84f20cd433d4dc9833e371e24f84de9b8b0fcc2074dc385de079a6e0c1ff188936fe28f85270ced33de01a8cf700e9352e2468d05021600ac6a54dbd82d20bbc0f4439d805e0e726ddc4cb0aad36e61de84d10721343e0238d0e9b6f124c2478b249b6b018416d80e89b6718942b54db18d8e17c26d7c1d1032136b60e18be90be136ae022840507450e8620183a09b5309a428d4da78be21a8c35f4d17801a345a6d2c3f30819361e1fd8d869b4704346434da19042208c1c08828818f0d3c31940c3818e030c0104d9f805a00bc5024d9d897e138c2544d4f9a9e1af26cdc0cb004136662ec82929a8716e46a146c98cfa1b226cbc3ef081936562f385e50af9364e02383a49b2328345cc8a729b1f31a40354d8d801e00340684d8b8a3e0fcc1e84d8181fe36026c4c035073909c61b582709b0f00d41cd46bb804a0efc35d4d858a6207a26c1c407183119be0168b7f00e601540298339017608ec3374d5f875a357a6c0c3d907ae0bbc6bfc0fb1afb006c0f44cb186e2108465883d09af7067c0e2455f8b6a17b22abc55707b2157a303c0bb024e0362302c6050c0e0f9a6bcc00d002e065a6bbc3c5007e330263bc53718ed35d630186209ae716e42f84bc3808a1014041435f869a15e45e143318c720cc41af4d718aea18ca6b7c32f06bd35b61fa840c9ad714ac2ad4bc597622f141c24c73804e05a42688c729ad3184c2ad4bc5805e014c02a839d058e2f126b3c6610cd9358e0e18d63097109ce2c682729acb0f942ac4d638d46197a6b0c0e501ba0ad2296c55f0ab218142964cc78992331a6afc497081535760178c529ab70ffc08580769ab314dc6794d5783e234ea137c1b104dd355625983869aa700d41fd80729aa310dc1d14d4f8cfa0b926a6c3cd00d9335e1e58cd69a97120c21583a29a93084403b46bb880a00fc1d286bb07452ebe2008bae9a8f18646a2c49908ed350e15f85ee9a8300bc1d78c528c970f0466044d38c960a3a261c4c309a616ba69fc4d1032934f61fe856c9a7712cc6834d39884234a269bc0d300d5316e0e68c5a9a6b039c06f82b49a670ff41e84d3187021e8a697c01b0136065414380b09a5b164428d4d2b813e03b2672c16919c9313e1158c4e9a5312342384d27820612340974d25843a07aa691c4d117f9348628f856c9a3f0a6c08f40ed820e03b20b9c173001534761fb839c9a3708d460f4d198082010c15a4c5d823631725e2c19f178a1ad268bc017032934565ef865d038d344e2c184ed0b0d3446264838c9a1f012415a4d0587fe3412686c09f0165342e01a83fb1a09342601a83fb020a01ca683c51f0a8931d60b48c748a87147c2a14d05821601ca681c1e503d2069c1a282369a03139428a44a982de12a20bac175016932de0118cb699ff08640f24cfd97be193c06c4cfb8112101c62f8bff183133e604480391803101c6004c11880e3042296c52d0b5d2fde04f8bf699ef0e7410584db0b01336e1d78cda99eb14bc29680e099e708c40f54cf188da0bd407d4cef8b0233b61058ce899d707ec2ac4c5587d23152644c52b080616246444cd987fe3362674c3ff16fd339e00d819298ab135c62a4ba983762ea2672c1ff0325338e29881fb03c90db623585ae84e70234640822918be045c08a8bff17060db41394ce184622f0266fc02f073a2ea41c286b1093e067c26e85c119bb1aa435184b899b70dcc210838299b304340394cc188062f9233cc1ff02d2075c66045298bfa19e42944cd787d2132463c4cd58a6207ec65d4cb5804a32d2669c1bb176d33460418135010d333e1a4860f0c5d12f626384bc8cef12e435286768d570f4c1ef85588ceb1aac33a4ccd8416091a665c08100820ad2664c4011931331e29585890ab1331610e8bc081c3109421385ae81b7038406d4cc387562fc2660c023197f132c0c94cbd84162f0265dc3e90b1e13242ac4cb988421ac265bc1d700c932d61df803f00cd32ce0ea82e08a93)) (q (ReplayFast.packedGroup 6 0xbc1b8809f070a0e0c2e0800b1bde068425181650d4212e255ccacb005e314c592456396de2eb42b083f719bd0916098837f00722ae404480e3048a10141e183a3176a3b2c03684370206045c0888a7d03e638dc2b18abd1a762a1a53ecbf31605091655c8089007204c412283cd172e33e4619837114fa147c1e84a7d968e19362598c908ac707740e683cd01c63982122cab901c602240918039009a04c41b88a7d150229fc5418b6f07ee0f345cb8bf100da2d140d881cd03ba07bc5ff8cfb00fe2de41058c4f0172363421585270c9a0f442b1824509020d446f5464d87ee0e641cf8003000206040bf84b5095e0e0414480b301b2193c1ba864c9667317463e4abf85de305a55cc131157234e455f8b2703e6341c6ab84ab16162c5e0118b1583ae301a55fcd39026200e41e68a2b144e08c429b8b8d01ce040c5f98af682d73a84697816b09d62e240b38abe82d70df40b58020957f398c60f4abd947e290462d4ab9826234e459245278a4e0f42526ce8d025904c61b88cb907660eb40988a4d15722af471b8d8b157d2b46707829106d203942fb8cb2949b04c465c83ab00722b442028e81074610dc526808901c630640368103022e04447698c5a949b04c45268371162a37446c58b16962b374458a4ad1949a04c465c83ad07562d545ab8ec70a3e2b447658b33162312cc0fa854495a30eb45888b59081d293671b813119720eb41d58a4d149637e465c83ad026237445884a75882e10e2098ccb9075a0ecc1d5813114ea2d045688be507e2103c24783711b162b4a5f2c405075601145f24ad187560eb453a83b307e2103c2478ad0968332e41d983ab075a04c453a83f11d06103a53ac0391d960224071806d036229d42028e8107462ed45e18437022e082c5db8b4103e6091a5a0ca4318b529d60d880e3011200e453a81f3048e082c041807f07da101c08b8115081e121c0ee8ebb14ee355c51e4a758362022401c8b4114e629d45db81cd03ba082c6f04b2f87e63482098c13106e236dc6e883f1081e362c71b8b2e9b6f32e41d68dd108130fc4207848f164504c6098840907e6103c6db8491165910266e88b2a826332e41d6813103da07bc71b8c1b168104c671b840716423b64204813106b22dd2098cb210492082c60f810302613b66207849b16e93b5e26d856c96b3126c5ac4ec982223b2276ac2cd0569398662d8e610b3216842f18ecc9da72fcc50a4b9780462e5a768c10317e53b3e55083af1c6e2bfa766c42908c93b2e0118bf09d93367417780f981fe0f9407c45138af215ec28946cb97e61b2c6464ec787e60fbc5ab4ec582062ed2761cc5b01b601b26fcc08901c637e467d4ec198762e7a75fc40518053af62fb82b49b7f14946df4cad8a6e32b20f0c32903c20c8a75dc1cd079a316c73085e308cd32de044803901c632da75cc51f1a653ade71b8b3e9d6b0b8c0784eb38a3e0fe41e846cb82061b2a242c107090939be20382310d3e39bc04340ef820603ba758c51f0a8d02ae055800a99bb127c66e84dc8d6b1abc35486b49d5f1a9c35e85f09d5b101c2f285e71bf708c46fd4eab97622c2a754c317032930f601183cd18793a9e051802097d32fa42f74ea584fe0a0c0ca4c4d80723132751c4db1d43164428a4e41879a390274fc1fd1835325e0818c9693db0ecc1d689ec9d0310147404e9d9d320ebc5b88d57167d3a6e24684829d332ac46ab8acc81cf101c1188c1f0072046c08c8c5b05de07ac008816d01cd3a5e5b783af15953a5655d83af16a531ee0b68c7a9d270d64249813081cf039c0354e8f82d23a3a119c407046506660e481989d23028c07e423383ae08ca747c2ef03fa078a119c039004601ac0eb803901ce08cc2738bbc81cf039c69a8c5d1a353a361ac8b7a9d17124c5af4e898cfe1962743c2ef06493a1601c80231809339e0078ce69bfb289c6fe89f09d07123c5644e818bce17a402283a89cff0234112811700fd33ae2988cea965f123c5974e7d8bce0ea272ec3d31cb939ee6958aa09cf30fc41e84e7781ae314c00080b09ceb163c6dd4e738a6208740f34e718a6208746e14e6f8206188c242436d88da0db272ac5311ca939b600d80f49cd70f5c1f2855c9cd3004c00f818e9ccf0a440c84e6587a60f7c2ae4e6387b60082665cbff199539862f480cd0569397e5f0869e9c8f0eb46cb4dc18956184c2ab43318c720cc2655c3c7195531de5f58c768d1304943444d5f87de357a647c373191d2f8e15f8be28cb716d42f8416584f6059220ac27b0cb50dd61ba84148d6f09dc35b4dbd8402391a6c4c3fb1b1136760fe8dbc8a7314e46ce4c7383ee31ca6b9c2bf1ae536662988dc0895314e42544c8385a23662299c533190539761ef855a9117222443286431115396e1ac82489cb30cfc11b4e57820603f22b3c567090939561778d7d01e9394e10f8dc2973f2e7c2be4e5187ea381a727c27d04ee108405a4e4d84fa09dc06b80b098f30efc63c439d87de0ec41ce42ed81fe0bb2725c2fd06120562724c1f905d6086c0f14e478a62391617581e69c8708445db4e419a6a01aa5f8c03901122fc271fc11718b538f61f98e069c77007c0f24e39875a2ec271bc0450c9538d60168d04985b0dec6164e33884211c2137c20b04dd2ece29b858d176538c65ce8c609c5f0dcc1fb83d09c5b) (q (ReplayFast.packedGroup 6 0x2e965ec832081170f3410e808b00722e9404183df1895314e0bd86b6989707e40f24c4785de03f261fc1fb0ab514b610385570c3e14b2617c16d03d50e8e1e283a29847086c6de4c1f87ca07a2235cd6508d612f260dc5070aad30562c786aa9823179c2f18518970309fc76a4ad3843e305a278c21f1845066620281691d1e39240f1811f019a06645c084f709e22b4c1364be5843a31f25c1c28718e12b4e17b8190958f2b1c5b983af159d2b1e1d683b31591056607f815893db0a0414181ea882b184c190427380de105465c8b4113da09cc1d78ba7158d09ce56689f113ea09ca563cb7114e229b413949ed968232e40378415174e0ecc1d68ac713da27ac1394a7594da0ebc4f84a4d859236b2326cc11002e08a475682730502305a219c3ff07a1105620a868b14ea32e420a864d00de10cc5268ad3036206040b08a9a95a710542c6836b14fb087c0fc826c94eb01bc326841519722ac41d78a7c886716341d584ab09662ac45208a3f075e2cfc2728403074229d46c9851108662e0c2fa8ec0953707e4630464d99720ecc1d68415149a01bc1198ac9155e12cc2a4441595362d0465c83ab0c9a15145668a4d15e210545be4a9b99720ecc54d4ab3800202d2326c64d00de293455984b31a0e15245694ab380de2acc5e28ab48c9b293465c83b30c9a2d1c5e7cb49178b18647584b59802e2f12526c1f503da32e45ac8a4c978b00440334b598d162d641d5837f00de2f3c7188aae96b30ebc1d983ab0d1638c459f4a4d949a01bc5ac8b4115992d665268a9b80de2a6c568c3f5153f12242074a9b96822a7a1d3c03f074d293654d8cb9076629345688b7d16af18646134b418a3e2d02526ccb907662bc45268b4096ab16943104b4186e234ca54dcb41197207d454d806f156237a455a4b41997207d454d83b3168e2b462008cb0957f0c0c0f44a9b95be0ecc0378a9a839f073c63a4abd813e3ad255cc5e50afd29f61198b3e882b186420a426b83f209aa53ac3c11a01293628f868b15e1105660a84150a8d151604781cf193d13061b680fc895b0f146f944158a3a32545bf43cf83ee09b2119c40309ca2eca0d0c4cf098216ba0ccc045074505ae30c8c4a82cb07ac6178c4680af06ec02b4131891a11ca077c3d91b3902c61438190815705a420280451d7e0f0427483a3086e2b42029c0ab0262014c1b88e3716ba3ae45ad40ab8262014c5ad80ab0c9a2cd2055c13100a62d6c5a981a10262014c5ad80ab16a632dc74a8abb07ee2f12055c13100a62c4c5ad80ab03da07d459a816914a2293c0b58039004630f40eb81d3031e034c06f8287189e02c474780e7813e2bea055c13100a62d6c0738b5d0a3e02ac098805316b62c4c0b583cd01ce2d74077851f02c905ae5a98e951aba2aea0b2c023187a075c0698165187e05aa0b2c13100a630f406981031d1604ba073c13100a62d6c07381ed03ea306c59a40e782ca08c407341658262014c58980ef805600e474a8c531575039e2038083013204c402983cd080e307c0818a51149e03bc28e8bf301ce2bea077c13100a62c4c5ad83cd14a2293c6958afb046602ae59a84b30a89014e07783711d7203bc09880ab02ca06640298245879e32c2029c13100a63a0463e8405008a0f041d18437150e313c2fb820b01de07cc1238545036212ac6964199820604445f98b0482cb38dc02940ef8262014c0558e37008a03bc75f84db16f20ff410585710c4a2dea077cc7d0206044453e40ab80a6091409880991786082c05580ef0a3e011475f84db1a7903be098824500a6026405581f31786082c0778b271cb62df2077c24500a6026463f40ab95962c9406b8bb502062932029c165026203bc0558b711aae2cfc0f98d070332014c65c838102d207f47648aff013e323405982e3009e33340f140ab82ca06641d78385095a2eac0db8bad06e23acc1d786b1005e0dc405584150d52137468e419981de04c412281651d3207cc5668ac507f2147c68384ab00a632e41d583810332082c123856d03623a8a0ccc1f31a0e12ac0b481fd1d1e079455083df013e066405a82871af1014e0b280ef048a04c40298e991d3a3aac5d88d5d167d014e1228165026203bc53a8053163e2dc40b281f31a0e12ac06b8abd070202dc059828700022ae40284abd81ae39dc02b8287157306c40fe819080a70ebc1b8802f00a6035c7598b2694eb2b1456681a186e23aca077c16501de3a7c09881f314ea101c75682310a6e068400b802b0082010c60b81e505020bac17c82ff056a35842fb82e103622eac0288b3f0966355405781828343021c081811115722eb40d04ab997e62be253ac2450262193455845638bee0b82251c6190a8d0e0e53a84688343021c081811117e62bfa055c0ab00a50666043810302222fcc55040ef848a0264600819902ca04c400b802b01de06841d78b1f18522cfa0d0cbb100a6035c58540ef826209142038ab10462305c55f8bb1183e0b8c0778ece83330664098824502ca06841d78b1f01ae08c458f8407183e040c096835916e506860f98aa7080e2b3c72d820b183e040c7494199826209141c280991802026462f8407005601041c181b103aa01546fe8aa713ea068468d8198870712ac0fe8c40834327d462e8e7a82cb09140988e9715962dbc5d68b450ac62de455c8ec91606) (ReplayFast.packedGroup 6 0x12e02581bd14362fdc20541bd8b5a06f41bb8283050a0084015840b07ea0a04039810301fa0eec1eb8c9b0c2d16b60258a730096102c1fa803513be01d2025c40b037a335c0388377054a0a0c153828500422874025440b837a288c2058a0d0b5a335c4ee45ad9c5a16b450ec3e9143916b60268d9f0b59102e0de8a2f081516b602a81b1146a1ae42d64a3d878e3152517c3e9099228ba2d6c5ad149528d6141827f09ae0652519c1bb00a9102e0de837705060a14010804514e60d542054a23837a0ddc141828514460084022854b14e6022c205c9f707de0ec42058495152d28be1e383909447152c5064a1d89920ef41c841bd837a28744388a0c943b00941fa887113ee2dfc4efc2830502082c50981e3042207e45294809846e27b20dec025037a21c44fb40f585020a1408880ff01e906f643881bc8c2f122423841bd825206f45298ba70d7229ca0dec027148606ec0f781290d72091c539820b18fa040c0888bf3143504a61528299054e06f411c88710252014c30b8a2f14c60ddc1aa809913ee277c60280271486077c07481bb1011277e4388617025206f411c805314c60d544fb8a2f008a337c5394617837a08e4438812900a60a0c13f81f3143a185c1aa8a390046075c0ca84ab1a0e27f453246179b9e06f411c809903e621c409480530756277c1bc8045178610141d28c050416136c1238b2f13fa185c0138a6493bf277c6e88a22943b28cc50e89df8d7237444ef4a1d943a04a40de8239146602645e1817103e6288c2d6824b06b229e2519c12913fa06f411c88710252014c1aa8a1f14ca0fcc6f38a68943b06f40f9823910e204a4029820b143a0d5450f8e5b14d128760de820b176e06ec0b8812913be08c471e861693fb0a0c1408d58825304a46e889fc825304a410581bd05060a041088c171ca228ca509c2830502305c549449b941a36445bf8d7713ed04a609489fd07ea103c094848f146904a624d81bd04721a140f68129081e37141f78a0f140a08e434281ed048e07f44ff81bb1aee277224dc1bd04721a140f6812909362842094c3f500ee0924094840e93d7101c5c68c1d0109262e1f484c90aa9253e0f6885290e30804429c28305023612407c2090996315a342c2a505460a0c14081e303d214dc11b461793f206ec52245ad93d606ec51e41bd9ba206f2248c28305022b4a127c12101e906f612784910379152e141828103f636122a1c20b182d14b6141827f1a7d12464fe82a305060a9c140828503f204845fb8a13183e03f2127c1bd049e022c4ef84910d72288a248ce37146612246e2441187662f42127c1bd0822022c153829901d20eac24883f108e2107409886130a5a36ac700824e8a5b0eac2d682a70872128e24e8460849f0a0413f8bb518fa093c12b832086bb0a0c142837919490d5601c8c74837b1274151829906de28741aa81bd092e209c1ae8877063a128c2d3859f05060a04310854b03d1128e50e849706aa209c0de835d10ee0c74424827f10a60a0c438817d146e065c01184a286bb09fc429828110b20cac41385a7054614b41ae86190c72294c43988790b1218ba296c5ff0d0a19f417380eb020114966bb8a4a837b06f442e44a386aa287414c82a713c203a406b880e86ab287424b859f050616b413f8285012a026401c8c75148e357c52583791d0a008451b805f08521084648898b02f6253a0dec49b14ad06d624e846883330ecc65c412f883a0e4a04dce3d0116026c0b58ace8137026c09783c7000e035c28f8b730a86128c25581f5036a2cfa097c3fd008a101404d83bd074a136c06b851f0ada082c04ecd2718f9026e6e8809b16822ce40fa8cb28137001c04d821d1d1e34ac57f409b8406074410e819918f9001e04e80070116026c0978aa7011610840de8acb0116351c56741bd840a39d43098d45159d04be66d809b813631fc09741b583a2009c1c9841d170602da097c007013a31cc5b2409d9c8e38f4003808b0d7231cc552409b998a001e04580070136391c5858d411561026e003837f037a391c003caad000e027458583c719aa2d145e781ed043a2d242a18619093212ac23b841d01350276045809d07f22a8c6f38ab4800f14b4003809d87620fe42064007955a001c63f8cd51649026e1c6839307b2324a003caad0a5a335406b802f06e6001c0f681f5043a01440b9809b013e2dec58184991b860bbc09783e51cad001e1b9802f01ae01440b98007036a39341fc8c7f15022dec24c813306aa38bc0988d290a4e149430b80ad013914b6556852d19aa3472690c1e307b214ec0088caa984b0bbc6e181e307be309268ec3f90116347428f81f51a42128c5554d2187f2381a68ece071551346e31288de8a5b2ab404589f513e231fc56583e90992163c68084250a59344620e8d0187d20f1c6884aad811634045568b3919be2c22680cd010d7206f2680c3f901162b045528de71585337e1d88d5c837b337c63f8cdb01162b2c103808b18e239c41718c8d15410276005817f014202740de4cdf98fe2d940458ac1163200bc1b980d700a205cc04f8afd196f081c7384cb3978a2da22a1c6190a85327e10e8c9583f2370a63fc3731d652fc601283c917e131d61bb8025180931c60fd8e728eaf1d5c0bd876098bf0874671426b843a09aa54aca93152a0ad20acc11102b1)))) (q (q (ReplayFast.packedGroup 6 0x1af440c8bdf035a067c41540cb81c60b4446a8029031a032c45c830b061a0bdc13f81c108a6208c2238069148a047401e824f11ba0d840d2806c91bb0dbc19f8c2a90470b4441188d490df0dec1bb842890470bdc185886e88bf24945f4893283830b4446a830b05ee21bc46a8029031a032c45c805904fe070419f83cd08be17a403641c191aa05c4065804d11720164185830d061e0702223c08b088e0dba0e0c819102a20c4411882f104e205c11d819d0c82070246ac2d117b200a245cc155093921be2378c2a90db132c2c848398c6a23c241ac86f0b66247a289c8d30c6a2352237c33f04ae0dba0d5c33f04b20dba099c2c90be1032e0c5802880c70ccc172405985a2018c0148bd90316117422d844901d2032c02c8133061a1acc1b78341117104ce2f1836104ae2e042778bbc819706340c585e306160bdc03481ab1855018e224845b005213fc0a8813d107221cc23d886c805300a420e80d3050e02da030c42111b100a6031830b061a0bdc18782d100c204cc0a880291b6a146c13486b30195017604c89df012900a603180610266054401482d101a60a1c6da80e9124201742378da9180e20d40f78513169d20d62898b3a88df054416880e900ba36d4069828703e607d42378c071662144e21080b688df09fc1b0826911b904ce16881c902aa03a4187830d0616205c0e48155090e018c014835101a6373441888291b4215040998b1a888f0d0419f88d683930c34187846e80c30c34187845b08de0184168816782a203a2030c5cd00c60b44149802302ce018460341678b9a0c2c1688c030525018e22e8063079a0dac0b3406385a2018c22384590392093c491813d1069072616882a906de0c341858459088e04f415482d1106a2e4463b859b05260724273851318822ef2495c4b316b5237646e851a909712cc42548dd971e1442014c27f061e0c2c014824f061a23744958d3b1cca155c168858f06de0d0419f8d3d079a300c641846e9a7b025402c80869a7709fc014824f11ba24ac24e4c0383ae2e5e6208b96925705540a8813d06c6069406d48dd8052093c0b3815502a204f41b18b81034b17a441a416785a203a2014c30f061600a42ab82f704b231ea014c2a905a200a40a8836e80930f541f1855c80530c2c1878e65005201242748c0280530c3c18585570552069401481670b120b441b7813d11ba0a4c2ce859b0c5e10e441a48df80860202014c2f71b320b44154836f1906038c6808028834b0c2c0d381a505ee078a46ec15506dd236e39080209047208c2db882e91af00e403f48c1906220cc31a882e8197237446c88df11ae236c46085bd0c6a032c35e8d6e90df16dc2de893890d70b245dd483b847621aa41bc6410c6e24ea41ac83710de20ec23c883490df11ec23e886e83570cfc0d58b80823b04f408e49298c7624f2493c927125218d44954d2f926a18d449b4be98c8224d2526ccb915cd059e0b3819280c7054403180e892470b441e680e890d70674526483790f221ac23f8836823b0d0408e424f8bca0d0c5c041c185922fa40e041ad867e179c0d68b80823b093c08e492197f603a245fc63512ad22ee00f81ea917322e445d892108fe24aa45dc47d08f6248a45cc8bb117211e445f4d2d8086088403f446f9062209c23788229a4f0b6c6da80611bfd199633f86649a3b038c6a64cdf891238ca662c4f508d12e7e5cf8b94996b042c54a4ca1994207aa659c21f1885329e305862c994b122c2384c9b834e08da649c5d9032d31ee29881e698d7031408f40cb8cfa032a5afcdd316bd311e0818c4698cf0fd46334c5787fe32c25e3c01b01f901b60368069007a34d211ac23517191b265f08c168c3717fc30d86c905cd2eee0ce823b178d288e19a8bc8943b288c5dd8a1d13490e9e01f83bf004a32d4034843f09e60e9a511c6231445286e31e8a1a98ab08b463d4c4584023952609c401182514b6013852c81970cdc06546bb86aa1aea60fc0451d7d2a4e29b8a92944f04a45134a7f809629fa60ec3fb18d52f4630583e6979f06ec0c0800300a12ec62688bfa97070ffc1e880051a092d0628f8d3c965f0f2462a4ad3875637d2556c3b317612a8e21d8daa952f07d45e24a9588023522549c1f91ca52a060128ca694e707f46224a6986220bec0f44a639d52064a52bc579069a18ba522c00f002a01a2521c421104528365068ddc946b0d140f44a2f943a2eea511cbbb1446287631e8a1c944718d44d14a1d8c86275a50dc6350c762672509c6950d8928360fa81f31661185e20e86168cef10e423145fd80a6024a250c4a10a7e17f433b48639b9636c20e2c28f1ace071235ac5df093e1ad2300c63510c516161188c888197180417240a98836032c0544545805a1612206c12914b907de4fb8a0d081a04a402582730a8a27941fa81f716fd15161d5854502512836094804b04e6103450149f7892235b46d28a0e83ef082c141828103ee078a24dc6210641103601381d10a590e9602284050749081610281d1099606420deca5513fa280203bc283050a0de4705404b90e210344fb812900de012c531840d13ee277c50683f5054a0a8c14c82a714a606f403b849b152a08dc20789ed0a3a11f42b749df8116014a206c3f10096298c1d9840c8b5b0a0413f836b03f20c7a205c3f516fd06f610582111425) (q (ReplayFast.packedGroup 6 0x38fa30bc5891ad516b628f83d1000a2eba2d5c1ef179d167e4e789d10c86267a2b8c57112d218d44b345718c7a18e44b9456b92ee25ac32189748a9712b42ad430187c6007c18081e88a8712b410480488a4b0ddc56b85251971133e21484cf192514b62a887a68a4b0ddc56b837915b20eb456d44ad8c3a187c61644a182da08ac715449b86123662248c1a30ad21b320e1c19d047e070a113c0ff1889019e2c681db011e089c033444783e6341a21fc03f078a01aa20bc3b11751105604486ba881713441e38bfc87e707940f3816f05e20382141c1ef03e60a0c58683f3162e102a053c0a70981102e0f98283155207bc586840b16421ae4592440b881629cc6ce82e3191a0742205caa90a3a14dc5958cc915ba307c26d8b2d07fa36ca1f9c1ef03e60a0c5868a2d146208e459284d11636014c2058add07e62aa2205c1ef03e60a0c5868023164a08e402e81d7095a391c59043f387ea07bc1d9866e86bb14ec1788a72850707bc14184c906ba0e762558c9086bb132c584428383de0a0c198cdd316150a163098c26850707b40f7853104722efc0b48d9909aa04041418191032e008c14282fd066208e404c882c86630d7c2858099103620cc40f868d105d0a162ab832905aa06aa141c1ed03e613540808d9905e214c45df834504720c0c17b85570cf202644148831103e16ec12088150b12142c317882f10660b1419842818b76128213ac3ff042218942b8424f853608da0fbcda519ba0e720f1c3ef153d07466e98af6839334f404c41c1817e036206dc5cd05a60a4a067c0cf1b35030e061802880cf019c01e803b1d85019e0338069039a036a02ac055050209fc1b585430382169c2cf8620837b184c239405b80b606f402a41c18a960152094c51f0391016e02a81f90252078c02a8cb90756016c4f883af14da0704513853d00ee16ac2d3859f05460a6414182a704fe07dc26c81d1031e2a345c8800d01d2330406b88110c4a2a1a0fbc27f1b5e28fc24d884a8383016c02a8091082e3764543412980aa09cc094405b80aa152c0e08a7f00b6147c1b8808b04e604a450381c988020f420e0c07714ba012c29e8055081a023c04581ad0b56167c13f81f70382136443d885502f6076c420405b80aa01dc02d81c9150e2994139804a83c701dc02a827314b9016e02a812900b50726248805480ef015407e8076837b152c53f40fd811601bc0948a27140e111c682407780aa01dc07e8129011a0a0c140821d03d614740d686ed1cf103f62a5849114fe2a1c20a8283050208745d381eb14da1474717407780aa01dc07e80ff0b5903f603b80fd00aa0dac025853d102503f65038bf7142d01de0948a0713e238d4513405b89222a1a02ac05b146e293c025853d01fa28040298a470392278403b8a4b076200bc02a40fd80ee072452789e11496016c4ed82750762307203bc1c913c2293c02d8a3700ee280407e83ab0766291c268861717f901de527804b0a7a016c51b805300ee009c52340fd80b628dc07e81e3004e06f20f1c379180903f60e489e1001a03f46d18a1480ab14b40d8805481fb07244f0802d149e0fd402d8a3700e6040c140828501fa06f41eb8db88393016c51b82850d9e292c02d8a37149e075c21f852d0956291c1d68384837b32e4523405b837a078c01f81c914aa016c0f68a4f0096341c2598c75148d078e5258373039229540f18d8b149d078e0258a4e839306f40f18355140200941418281182e0d7410581c883c706f45238a4f009638e429241bd83c6158452789e105060a0460b81bd0416102a0f1ca4f009627845568a47078e016c0f682a502e20a640ef8a4f0096295428f83f3035a341c75884ab0a2a136c2b58dc50c6e2d7a02dc85314a606b413f81f5049e016c0bd896280b7294c0fa81e302e206b41528299109a25040ef805b18e9093e683824f14a905160a2808083c71a1452341ad83c620640d681ed049e1642342c0530d0920664a781ac83c7152c0f1449b83ea28fa0f1c1ad03da169c2cf8283050209fc0f182590935204e0fc85a70b3e0a0413f849a8d1b18f45f143a9880a01146d584f70751105e04684158136289a0d6c1ad082e152c53f851f05060a0413f81f903c6096420a454383f20c820e0c1f7147106b620b81ad0a8627e40ed81c08a8706b45438129082e1ae453b8ba7141e0fd4207848f153107060d68a87009614f420b8239038204a456989f68a6b18d43d64495833e0712229c5510c6a1eaa223c02b18e910fe0118ea4882b10542a34417835a21c42c843a18dea0ce631e86f0849f27f434241c18116277c1aa8a46835b16340d689fd038227c4503802d07fe0a0c140854300e907060e08b5f1bd228020e0c2830502305c10581c113ba37a44fd41c18332091c0d881bb0816280c29689fe835b35dc1418281182e27f410581c1035907265cc8a4a8383070453c8de9140907061f78b99081e123c50841ad94da2e6450341a5869e03345c885a508710636346800d077a0e841ec8535071e0e4420b8c6e82cf0ce405d8bde8197125424c8b1880530b44065816701960b4401480e8823b21d443b863510f101661ec853b195500a645c8029087e0722014c02905a22f640b8818b027a0164185830d05ee0c3c418882f103a20544128813102e16cc2ed82c904f2030419a85f11076) (ReplayFast.packedGroup 6 0x105e00183791646103c20b820100a5105e0458cdb1555103e1bb83ef86f22d8c5b483ef081e0ddc001849716390eb600180bd1ada1492184c30903d10e16698879c83ef0f8c40e40bd80060ddc1bc8b23075a2c72001c4170a860de4001808f00af2b1c65c400380060f8c1f083d5003e0f6c5af8057017a07dc5cc8c3904162df4610830503c907de05e800300ae00d41fd83e1003a01cc08180f7021a2c1a05ec4170006319c02bc00300e2150c04980e300ae000c03885431052024a02bc00306f201c42a18093009a2d7c20b801300322d0c0f780570756038c03581b1017a053409a814b03ee21bc2348507070a0e040c183f5815e1c1a1c2c7030e5e1a243ce41f783de0f8c1ea83790bea11a420e85d50ba235545ba85550b12377c5bb40bd86f2000c038854301262dcc07183f514f629e4026812303ee30b42d885f50dee1c9c16585ef0d8a192406c80bb017a01ca0fbc00300e2150c049801300ae0eac00c80e300d607741bb837b0b360a4c37b871702ff02bc214871c80af0de45b98d6d0007105c2a183790d720e145af81f716862bb40f78089158e2b2435881bb00ae28cc00180af02fd07de1c28b5f0d72105c2a183790d9e02240298ac70a7a212c5a481f71569212e20b85430d9e02241c28b5f175a391c56746cf882e391c5794385882e150c1bb83790d9d07de1c286b1175617040db81f68d73105c2a186b9151a2bcc044808d098a17f235cc4170a860ddc1bc86b90d9f023c0468ac714991ae620b854306f21ae442580890d9e2b1c6d28e4716ed212e33c80928d73014c7238aec882f150c1bb837916d22d8c1f7841715ce02246328ac2882f1ae42a180710126105c0718829803230f220bc377167a1ae45af837916c62da42a183e307c20f5400f801300320f6c20b81ef158602245738b991aa630e4105810316da30840f28d970756038c03581b11bee092c2438351060a2fba35cc37906ee2d8c5b4854307c60f6c047808d15862b9c1d88da516da163467b454b87c60f54103854a8ac735842b1454386ee0de42a188290d722b1c5b183b115851ae62a188290dc6212c43486e90dde142427b850d0de21bac36c8e290d7a1a9c35c8dc890d31b8c28086ee90970ddc65c8ac29053150c1bb837916d22b1c1bb8cb916d1150e2a183cd0dc5150e009801919851316548837b098a150a1d1c03f0745209629882ef04022f1c0f4481d803e07a23bcc0ff0222311232fc2ef040235fa327c1f31bbd171601283c900d9099616a82650d6515ce02a805b00ee287a0e9c16903fa074a25cc77b0c861de201dc03b1d4d0a3e1a0833f0109094605d832f17bd00a60148311123900a640e802881930cfc128836e80530b64064896d005222a44a682c7137613fc0d584f5136e25f44dc8179177615cc24f865f137a1a8c2dd8541097108ee2df817704760a3a2b9c315123908ee6b3823a819321a40a5891c805315cc22d89b50b8a262401480c50192193a2e2c4550b89193e32789ae8b8b0b642e282bb129a21a41318bf51b6917162e289b709fe26ea2e2c9ad0b8a253440ec50b137517162e2881d009a20940cf89b909ea26ea40ec2d9089203a422d89af018a26d4327c47b127d15ce0a88868847708ec712449587923032199c48b09122c1a0b3c2cb0cb503ee68c8086817309a41a1830b0622059c07d8df10af215d42b08823177217e405c88b31122238447b833305960b1c47c850b11890cce2ef81a3103a1ab426e86cd0b2a23d419984ff11f102e61348bb90bf215e42ba80fb02ce0d0c41183130622212c05c88bd11d2226415e8333126213fc2858509125a233448b819d009e20aa199c3351a9e17c205cc3110626212c1348bb90bf215cc2bc857510520da409180fb02ce0d0c41182f90bca06b40f586c1185e005c0088093056a013405c8e410a1621d415e80d90c9e195c33e86c705ca17c4199849490eb177c13c889f111e223444e8a230666068c15f8e88892b23b427f850b0a120af447388c311ca23a40bd804f0929212e2e185bf0b7224bc27f8938906302bc38e482984d203ec04a88290af227aa07dcdf102820d0c134836f053e0c4417c80fb172120ae2e1882582f6071207dc5790c1a03ea0b3c34304d2059c0a0836f053a20942bc807b046d20960b38141068609a41b7829f06220be45c8860d1be203ee08f80fb0036305a0b3c31105f2059c4128904905308042c84825904a0c4c18882f9061620a4284850b09fe23cc46388fd1056170c2df899090570af40cf804f038a05ec480482989ea240a412c2f904d20d0c41183111125059e134834302ce208e0a88ba282cf0be41858167057e0b2c450416786220be413483430616208c0ab836f05aa35c44798893120622d4463819f0b7209dc2ed85f10d6e1af40bd81671202238c2a78e0490470c4417c8269068620a41b782d51046224c45a8127104920a617c8311062609a41a8882911fe06c40f689070c82092c5af482982462096189831105f209a418588b5104623cc4838893118e16e432080bb16be17bc5f186c503763272411c31105f223fa40ec0bb1b9520661f4838e90270cb40ce82c11a29204629585890af915c662a8e408ad715c42b546cf8d16338402946bb8b1e155a262c35d09891a364e389c90c862662342c3f118c519be68e862f822a))) (q (ReplayFast.packedGroup 6 0x7c0f281e908de15e417e82d90a69012605e83ef06f612dc0d68589052a0514425833f046e08042a982b1097a01220a2c2950a5a12dc0d680bd07de000c1be837b0aa60be419e8049098e2f3429a814506de0a8425ec2f10979154e1f1801f040207a229ac5350aa61f9c31a87e48aa718ec32088048a6b200440186370fc5051600c83db02ae0512229c2f703d10a5625b81ad017a0a540d883770aa21534229830f01962232296c4b7035a178c256852c838b1bcc36f86e30dd6067c0e2452d8e8612de1f183d5096e08042ad44b7852a06c425b8453017a0c3c14a83770ec61e140bb8a39111912de18980bc87631c2405787c8838b0ddc1bc82bb0b7e05ec59b8b390762071205ec201017a0a5400187590f4e06b40d883e306ee007c22981e9096e1e8c3678179147512de1be837b09fe153426387a90f562f3429a4453803e004c65f44178a860d361a685790c650b461be83790aee2e22065c75702ee05e43c140bd852a06c41f7800306a2105c25b80bd01960fe41bb8b4d06ee0de45a583b105a10fe61fc85430a0a1ee21fcc50109fe17ba168c453156d032e001841707de12dc1f183d50aaa0ddc2c48b51169a0ddc1bc8b4b07f2318a05ec37707de12dc1bc8b4b082e000c1f183d5161e02f42aa858916a22d341fc8de6817b000c1bb83ef096e29241bc8b4b148e105c14a835103620dec25e80bd0a0213fc5a685ef07622adc17882d0817b0fbc1bb84b7082e0d4414a81b10006004c00c85430a0a032c0358ab7017a1ee202bc0570f79032e001841706a2150c1bb845b01961f8225bc41706a20a540d883ef00060df41bb801306f600641ac8241096e154c29686a30996131c5848bcd03762a9416885430ffa1414322806b08b61f82168c4c70996004c00c85010a9e01ac19082d105251a8e1bb8a1f0d9d14b61ac8377143e0eb429688b909fe1b3a25bc2950482105c29e80030e260eb429688b90a1213d427f84b70cb31964402863f0fc9196632286390fcd12de32c8143096d196637986390de912de1a98359058206c41bb8013003212dc37988050f7a1fdc39d81530bba067c386806b009e02ec4f18cfc896f0d4c16081b106ee004c00c86390dea1efc3fc87f10e7a054c2ef819f0b76127c387806b096e013c05d86a313c61962389c41700061c4c3fe86ef0c8a1f840a687248e27105c14a85890e261d0e27f820100911c4e001823f06a21bfe71084b88d4319143238800888b21d440086470fc9105e22284168a5b18f44598768888b0f8c00f8319157d105e14a81b107de000c1bb8417088a14b42a984ad148e0d6450f455394920d64510452d8362114a222c377088a12b452489e7037628ea229c01300322f52222ca4713ca06ec51c4417803e004c2658194852b114c14a85e310e212b214ac4531096386c20b829508a6212c29e800306fa0de422281ad0b122e2429687510fea14343dd84ad06ee0de42f48a59072e1f5a296c2c50c7a1fc43fc85b5093e369a222c3e307aa156445987fa882f0a5422980030a9a105c2298553098e0f8c1be801f06f62f340f4429588a6212c389800307c60f541bd87430a5a223c14a85e506be180c2ac885309790a563d4853d0f5a1e9c31d854d0a1a13e43d087a30f361e942da849f096e1a8435186a70d7e16d42f882950596371c37f8397088a1e7a296c7130a5a114e42587130006207444e88a10a86162445a8e2108a522d6001881d1142227445a88b31173200c31c8800916b212c40e80030e26228445a8542903b212c38980030e8620743a788b58b123882229c7a90f5a114c3d348b38c8618f440285510ffd22a600186430c72031c40148a187c60f5428585070aa91c4e3898899040222761f183d50ab6140c024489987c6007c449c2fd11230c4c0f4488f87c60f5428585070ab11c4e1bb801f00261c4c3a781ad0aa2153439f874d03260c3c3a0817d111b28ec256471380061d4c3a785890e261d4431a8df10ea91c4e3a783e307aa13fc2ae83110e2521e63a782d50f4d21de0a686f090eb190c32287e290d31c2c32186fe90970f8c00f820103c920a619e81ea903b1d4c31c87548ed717943018c2c8d9f0f8c1ea84ad040215722c3c3e307b6099416a81ab0b0d1ae6132814b064d1ac63dd87bd0c6a1efa25cc4b90ed5192632487528d13141c0c746178c2e1fda324c7430c861d4230bc7f50c861e922f7c79b0f76190c3de45d58ffe1fec31e87a687df163c00183e306ee0f6c1f785e51b2a299c31287fe8a871ff43fd86430f4d131626287e087df163c1f183d507de30fa292c6f3029a1f92262c7fd0c821fea1f7c377047210341f744178ffe18f43fd440d80aa10321f7c3ef07c6007c0fd81e887df163c1ea837b0c1212f467543ad8ffe18e43fe40bd809e1c2202bc04f0e19000e1bb83ef00060de402b4003875a000c1f18377003e0de405e8b2316c6105c4ef8aed03d20b8c1778de51601105e1bc80bd00062c8c53d8a79075a0f54256861716ee38f45b940bd882e000c26280bd06ee32e458e44c59ba2105e1d6800306ee2da45488a8d098a2d7c20b86db00ba12b41ce8048898b000c594808b15e63424583803507f60f8400e8c4700e5105e54681ef03e62d242628b7a881f0b5406441279c6634340938bf2875b0eb469c840e875b000c20b83ad1651) (q (ReplayFast.packedGroup 6 0x15d40cd83810ee61d343f487070fa604943c9419b8ede1d1c3e387030f821e3c092c23f0bbe013c05f812482f3115c28587170f7105263df87f107021f3a09fc0030c8a0de432c86890ee206943e8850b00061a243a582c1033a08fc27a84ff0a121f7c3ee87b30ea20e5c22a8dc70e0a1ab43318e2681d7018c001864501d61a243b887330a161d2c11f80030d1219641be837b09ea14243ef87b30bbe1d4422a85cb0e0a2f3405d804f0f22049613c881281d7018c092850b00c6113409280eb09fe115c02484f5027e1f143b987350f6a1d343f48443047a0b040ce87d30182104c1cb843108b61a6c38386611c4d04fe2dd8541027e0e040a4413f8e8a1db409f87b682931dbc3a387c7027f08f4160819d02f2127c6b1412580c6000c1be837b075a1ddc39b844d08860cb43e487d50bc204fc3f585070b921d3c22d8bcd0582067411f87090f2a049413c825117ad04fe02483810213115c3dc40eb80c6012400f80130032007422b80eb0e3613fc46d8381089a1c72075c06308ae00641ed808701d60424285813e82131d6c08486e2827f1134024813f0dca0e0427f86e8827f115c024813f04c213fc226876107021d7209fc01300321d5c04b41218e6a0e0439740eb829a1b740a686d700c6115c0a4814d02461b8c36880bb0a161b64027819d047e194a041c7b709f21d12031c0030c860d4400c83db0e4e150c222866d0106018c3cb860f14ae021c075876510ee1bc4084c261012903ae1f1801f1a85018e041800306a2190c1f1801f05c617fc075886900c60ae43c3831703d1018e00181c906a219b40908e21039211140a482790e720cbc1a8854306fa0f6c1bc84b90de204fc3b2823d00c61a04341867f0cd21a1c1ad81090336068c2758616821319cc0848212839311140a48739065e19b41a8854307b615842ba85790c2e12e40d186f1027e1d9411e80630cca085209fc261039103ae13c83510006190c336812101061ce41978543058602ec0758673027215d42bc8617034612e209cc19b00060df41bc84eb0c2e068c37f41218006150c1be83790bbe185c2ba84eb055218ca075c0030c86020c39c832f0d022f22041c0030cda11141a885430c860de41a7813911522f840d28d710ac215e43cb87d70c2e270425c897b04f217fc0d1875f00060d442a184450cda0d3c6b88617034604fc06280eb02420b9c03880830d0636d43348649047e085a3afc70b058602fc3398681179504fe1a7813f18d51d661a78b908eaf116c03547518092000c34487c309fe1d0e1c087dc8e2f0124283850b0e2b1fac1c087c88e270ddc1bd85d908511bae32c87ad0f5618dc3d046db86021e9a367c76b0d430a8c5ca46898ffa19143f0466d9172190c31e880487eb179430181ad18590c261f1801f063207a20cbc01f00261a240cb43018ffe18fc3f0417f815e116c384406987ea1f12024c17f06020f8c034804906121eaa292c01f002613fc2858a6286030c04024c04900060ddc30c8ddc86030f8c180817f06130c7400f830886030c040bf8003100218f440280690a860f8c00f85250cda07922ebc37d06ee05dc0bc87890fde175c26c466d87c6007c52b860f03d1020e00c83db0102020c2bc80c68a4b000c034854300920f8c00f85250de6098404a8591060a33ca292c6a10a49154e13086f2860305fc2a98301062e1e24336800308b61a8e24587e48cdb0ddc1bd866d0b9610a2336c70d015e1f322dfc37d06ee16fa2e1c0af0e190c062a9801f00260c042aa81930a161ff22aac4ff0ff90c060bf804906fa0ddc18085550b7f172426c45558aa61fbc3b383e3003e1e242e18b8702fa19b435287fd03ca0b443fb849f0975154e0bf804907c6007c2e386210c120c740f444c786fa0ddc26c85071cd105fe034804900061c64263872702fe191431f87290e5614b62e38d7482ff05fc38b84c70e4e178c13f85cd185a0d7406d417f8e3e131c393837706f614b437b85530e52171c0bf4553850e131c39380690e32000c1be837b0c2618e43958323179a172c418452d898e116c39344c780d21c6402480030c86191c31e87290e3e1cac6ba85d10ba61c7438b80af0dee127438f81530da912f63fd87ff0c6a1ff225bc63b0ff50fbe2e5886e856305f435b42a1803e31820e2c25d028901a603481c5053b0c4439241c580d20f8c00f81e905f61c92034c1c5000601a418883130e521c9c31a872b01721b52034c0690092071412c8003097a1d9425b87670c6a38143b4406980d2096400c83db0562020c043834106de0a8414e82d507dd12de18a871487df06b400980191c820262158c06904b20fbc18880950da9071603483e3003e0b640d581c504be07920e2c06905b206ac1f1801f10520dba034c2b10a12142c0e28013003201a40a8806a838b12dc02482b104be0be41f1801f09fe004c285830b032a07ac18984f50a1216440e2823101261b620e2c0490b2208c404981c50dd112de024836b097a1b6c0a5871485630124158836b097a12dc0ab86da897b0ddc1f1801f0026283453982f71c1112de1b180030eca1d7c31d86410ed22e543b343ef87c638ea158c25f0092000c188859105620cfe0ab86d485630be418983e3003e14d42bc81ea852b1ca439386410e3d096612f83e3003e09640f2414588de079205ec00307c6) (ReplayFast.packedGroup 6 0x12411c805b0a96064c2df8203032e0c3439241938e2a01220bfc7430f8504fe22e813308a200a400f8013027e1e14185850f0a0a064c06d413f876200a6099806900ae05fc09f819500521174228870f015e1f3a0cac2d90d6609a428486e2827f04cc16c81950a1204fa0bfc13305b20eac0bf8195027f13fc0d685e30266015c02483e307c205243c585cb027d0656099806903560f8c00f8c4b0d6505fe1d5813305b201a40d584ff00ae01240bf841d070205243b986b304ca097c3a681950ec105fe1d5813305b201a40d584ff00ae01240bf845502921dbc359826504be1d1c3ae8195857608ea0bfc13305b201a40d580570a1605fc38786fd0df21acc15d823b04be1bea0bfc2bd02660b6403481ab09fe015c28584f5032a05fc3f887730d6608ec12f8760832b1d5435982690db105fe15e804f105606740cf87748267018c0bf800300c601a409987a8821b04340e841338c8212743d0406980c601a4099817f8f4e13fc3d1804907de1e741c085090f3505e623d87da826705fc099806907de0be427f817900ae0f8c00f81eb040214240248e05029104ce02b83e3003e07a417d81330e5505fe1f1801f053a07a417d83e3003e114c02b87ff17c20c9a0bcc05704b21ffc1b2863307c60a8412688bb00ae09645f087fe80d3018c0bc800300d219043d0817f029a1b820bfc0630e3105e600180690c8204e609c814f067d04e600f80130032007438f814b1c2d01a603180690f5104ce1f1801f0c1e0be4064ca5703c901a6378814b0e4d015e031800300d2015c31a87a9000618d406482fb0e4d0326001863503ee0c44393405780c61eac02b830d0e51015e034880100c61eac0018623097a14d43c482bf00ae0b5427c87f70a061fbc32d86bd0d4e12443bd80c9029e1ca202bc75300d21e2402b87530fde05ec40085b9057e196c70e86be80af015c3e6806910021e242dc82bf04ee000c31184bd0a6a13b428087f70d62067c2ee844f087617c438687d90d7a02fc1cb86a717be189c270405780d220043c485b9057e018c3d580030c4612f429a804902721fdc2f886bd0d4e05e43a9819f02fe14043588133075e015c37984e105ae055423785690ef505fe28b84590b8505e600180690c4612f402485030a1a1fbc1c086b0827301a40018623097a0124276813882ef055c1b741398fde0e0427b87bc826701a440085b902661b0c33082bf1af605dc3b380630f5604ae188872880d3188c095806904fe05e2034c00300d204e422687c902fe1e1209cc7fd0c6e1f82034c50909fe01a43f780490f7a0e043e68195087a1f9423c87d880d313fc0d6812b0c46000c31b81390fba05e422d84ff0f06113403441398a12000c31b85dd002600641bc8139034a06543e18455087a1c1428587d109ea1d2c03580bf0fbe013c1638397033e37244f486ad0c5219ea0cac1ad0256188c0bc845b089a1dfc0ca817b0385065622684430f8213fc0ca81c38a161d1a0cac703003e004c00c83790362013c0ca806b155e0e5c27a87c6834b1ecc22687ae8273000c31b81ad0256188c02483810f6613d428587b70e8a05e43be813908861ec209cc17b057601241c085bb0bf6104c269813882f3178c1f183e10b9a04fe61682f70c2104e624f85dd0b2e09dc13c877d05ee1e32095c62300c6012400186eb089a1e9c3ce84ff08ae1e8c1c0879a80c70124001835100c6188c31c86eb0cda0eb422b844d09fe04263de80eb8f9a0e043f7406380c6201400180eb06a2200416281090fde16d40958eaf027d04ae0318805000603ac222835110020b1408487ef027217bc22087d90b6a176c0638ccf0e761e641978279018219c400185430256143432441399002012400183810f9a196c35e86c70d4e04fc063873b199e1e6409c843b0fb104e62ed80c10272372a09fc5430ac215e42ba84b90c2e04960d186cc82130424001835101d6018c20b88048213000c1a880eb00c620142a184ed0c2e20041628109024a192409585ef009212e411f81790ece06940e381c30ac204fa0e1c6630d8e197435384dd0b2a17c20d2c37907660ebc379826116a505e611f82c506f205e40e381c307660ebc0b885d70b1e2d4a0bcc2c50cba198c33e86c70be20df41bd85930b622e4c5e68798827f153c2a985908257150c0cf819d0c2e0b4425c41258006140c2a1410981d6000c1a885010a8503ae031855500c6012400187ef01d6042434440eb80c61fbc02480eb0fca042622b87bd070211343e640eb80c6201427a87f70fde01241be837b0a1614243a987bd07021f3422a85cb0e1a2f340958799033e177c195827908aa1c34161804f087a1f6405f8bdd0381018e001837d06f2191403180eb02121c7c32c86891716295c27f87df0b361f74285874b0582067c28487b30ea21154382804f10561e04169852505250426075806300921134092810908ae0d340a44109824a012438a8108824b000c1a8837d06f6141c2e484ef08b613fc1d687c90e9e1c243f98443179a0b042ef819f0faa1e5420980bf04f20cac14b869d08620e5c1fc40eb80c6000c02480eb027e11340bc8125075a115c27f8148824b01241f183db08862f8406387590bf2116c22b812509de13fc2c041258ac204943dc87450f5e1ed43d8878d0aea16f4209827903371ad43db41258e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x17407586030346156431040eb80ba032412f849d01d50176064831d012e178c18d805d10a612b2075c0570006020c0a4817f0c7e0c541c240c9827e025c07580c9033601762df81f7040601720d5c44d0355066e04b85c7010621bc128413f812e03ac2f184ad0006016c0cd8a2706b21c62075c0970bc600a4075805700c606540cd82690a9503ae0648097010600a41be837b003a015c031819504ba07dc19380eb0b962f32064c09700520f8c00f82d30192015c03181c50329032604b85e304fe0df41bd85cd0b5e182418440af8c7e052202ec05d0051025e06480af00520df41bb801907b6000c02b85cf04ee175409f815703360a54131840f05aa05dc1568341095a021c04b81d709b10a56057800304ee175409f802902ae066c06480030baa015c60885cf06fa0ddc00f801306260c3c256865483370a64151819a84ef032405780570b9e000c14e850304ee0a5418e831b1cd10a5639587270c7a1c6213bc313061e39a209fc2770ffd0326064825f027d099615d882a82f309943f381790e790996132873308f21cc2132c47d08fe1f42130c7f10fa611fc39a416787021f0209fc0af00ad03260578057010602bc0a4813f07c6007c06488930709032631e8002815f099406480af02ce146c014806304c20d0c131817684cf104453a4265815e059c065426180c60b5428d425998b6146a0d5c7150105059e06480af01061a8412c87148193032435082648257007409540cb898a000a064c01d0ffa02be01481ad015e09a4001801d0196099440080c90f120b3435981570d45032601481ad04ca02e41f1801f02ce183c0644167850e00a405c801d0ece1ae45f38752819702bc00e802904d20d0c41180b901961d9c38688010fde0b2c0b385b50d7e19ac0d58b850f1106ae01480b907c6007c22940cb805202bc05c83e3003e0d7c0f240af835a06ac031876b04b209942e9813f015e1dfc3e2871d063a0ac43ae40af8106174c014838105ce1adc057817105ae054c128831d0196099c69342518e3a0e0439041ab835a06ac1328062835706ac04181ad0f460e04128879c835706b404181ab04c2000c22282658b9e1daa130c1ad0fba0e043e1825184b2018a0d5c1ad00061114323876b0ba2173c09f41a3835a0982041c7b9035a068c04181ab04a20986132806284a3020c0d1879b0f660ae43dd41ab8f361ecc3df863f0005068e0418029034606940d5834310461ee40d6876b0ba2171c23441ab8346020c3d9837d06f61efc3dc81ad000618ec3dd85e30b8e16bc30483e3003e22420d2c1a50051065e12b8196834b095c0d580288107020c3dc41a3803a1ef20cdc05b04720dba041c0830e8a066c3dd82c9000600743de82510f6a16d42f886c30cc2068c0d285510b22145c2ba87bf0c7a0c4c3cd41a58f761d143da875b10d61db41688516834700a412d82610eda2eec3ad419b8e8a00a40d6848706fa004c1bd80190bc6116c27f8443034a0074380806b0f6a1ec42e087bd058e02fc2f084130b8e1dac2d787bf0bf218243c68279066e068c3cd819b04b61db40ce8e891725066e00e87bd0bc606b4256801d0f7a178c0d6837d06f6171c2d786090f1a09e42fc84ff0f6a16442b084f50335068e014826902ae0262041c0830a161eea041c4f90052099c0d6801d0f7a09443da80830f36055c16a858706de164415684ac810716d400e87bd000606c4041802904ce06b4162863d0be21efc35e86bf06be1dac353866b0eda174c0d1877d0d9a2e1c2b0875b0aa21642128c029035a173c2a680030ed61efc31e879b04d2055c02e413f85421f2a014c6ef052a094409f86e50dde06b401485d10ed60afc1d0800284a3113412842a18f760e043f6413f883a0124161829505ee116c150813e85ef0b0c14a82f708860c2c150841d057e012400186e902920e0431e87ba861700a41bd83790c0618c2150c2bf00060ce437780290b9e0a8217bc2c3083a1bbc14a825108c90b5e38083810e0d0b0e15f829508ae116416b82c3058a1c2a16bc02905ae0bdc2e786e885ef0afc377800305ee18f428087ec85ef1bbc0d680290ed614043f842e78b9e174c3c142d78b820afc01482d7015e1bdc385831d0be21bec35f866b170d0b5e01486d506361b7a160c39715890ae63238002852b0a54001429d86fa0ddc2a684d8852b0a5415c86e1053a1b9a15cc0290b8e0ae437342bf852a1b8215cc2950dc200a431f86ef05430fd437a429d8c8e1bc214bc79f08f21eb2126c24d0ea90a5644c802884ef12dc3f042658b8e1daa12fc5d110dd09662e8876a84a3012427f8457027d0936126847d0e59093623c823b0e9108f6195861a84770dec1bc80cd0871085e1a28d98842b24ac5a6406380c600743d54057803a015c402421382e2175a0fbc5c9098d0726298865e838f17ac41a41c386a228ba0cac2d90d6504ce1f48cc6817b016c206401d8c260072055ce810155026e60884a680d3048c04d40298de600760e18003005206542628535026601a41f1801f003a02f466781e8803b000c0148195003e004c00c801d0de2190470b41c38266000c014819506220a520d5c3e3003e065e12e81e4832b01a424e41938b3610a2065c0cb0e9a1d040be873e827f1ba437183810dc900a61f78029027e1ee4034813305b2015c3ff86b30bc6) (ReplayFast.packedGroup 6 0x1914465427197ee2bca134c9550c72255a133c42b09010996008838e84b335dc132803704b2335c5b0803719f234e458f42659aee0964133826502c9099e67c825884cb00e41f884970b1239ba12ccd77006e335c12c8b6116e6098e2458e3284b300dc66b8cdf15c637a45b14149804a0f242128818822f08040a440bd88da11aa01bc0371526045c01b82070266078c05e4117822e04346a94117806e0dac103858b043e32cc53e8be109e215fc2798c14817b02f408b82518b1607ec72f8cb2822f2b9466d8a9c817b08e403b858b03b60f34608811680ef01dc05e410d821604320f8ccd915f102ee62d8e40806f00dc0f88b99041600d429581e306e602ec0d78afd040204ca0f8c1e3006e2e6410583fb006a32442108e4f0a7a15841b980bb03e212bc25a81750142027c50c826907a107c60f18bc102f32fdc57c40bb806e2e64105852b042500de2c4852b03c600dc05d8251169900de2c4852b03c602ec01b82590b1214ac0f1825102f100de05d80370b1214ac0f181f104b3094457241f18b1207c4088869f0d820bd41798b9083e3162429581e303e209445608b19005e30a2128c98b0c26344423a41f1813216240f181f104a2297c52d8b19026238bc647828110f509462c4852b1316184c51e8473091a2c2a0f8c4cb09922ce205dc03700bb0e5465c842100ba11c201bc1e319ae00dc57280bb02f31b2c57e40bb83c6335c0f88b19007216241314037809a162429581e31c9e324433c826504b205e401b840704a230647688a16806f10841b98a0915aa027c5f98e33191a05d405a80b301760cd401b82891c3d09462038d95038105e612c81e302f2108412841799a7207440bc8bf284b3324425784b5095632e42108e4f0a7a15840f1826704b207c45048e2f191e09a6294847484cf27f4503425987561624295826704620962133cd2915b509662038d9513d6160408c811b09ce3af412c42658a7a2b7c0098a41038234e4585426387ee1234737426181fe07220c9c5a50325097e5f08d9884a32b6c0938ad4807b075c01183cd01c630f46c7803d06d20a442b1422d8a6e075c01181d314e6376c1758c69045a3902126c39107b2376a102c20504770c0c6cc42358a62084e1008dc284070fa461b41f7895203820f8c1111b0507ae1a7823481cb163c0fd80e483cb107440c411783b6163c0fd821f19c632cc136801700220cf42b840e5843a023413840678b1a08e402a81db004a304403340dd81ca037462c4083845e045c04141c58a7203820e0c08919f6077468e41af991a027c1718ca080b712ac02d41ab83e21abc33d828b096206e40c14003804605a40e98e8f0006313a0d2c6391109068e0fc82ef1bc5066e1778dc303d201ec5e3419784ca02d20cac229012d05fe2ef85e1073105e60818c4c82cf0bec07b4029879e13b4014416583c610220a4c2f103d1051617881e68077179c2f185168007000c01d40c38006030a067c003019d04fe0018e848273000c302412b80060f9a010c003004104860d88e4082130384315861081d700942688b1481970bac11781e6819308246dd40bf98b615c205ccc0f002e2a6a057cb9f1021025e2f38ab8811f118428484628107022446b406b84f609f400540638bb20b3c149405d89162b1a02dc41d1b99015e31c863d110d01260018c5117a22e42014c03d035d007e17780ff1cda07aa00ec1eb05fe0792001c0490006018c00e801f000600a4400845100060322014c01f0bd6025c014850d0a021c4c00187530fde314c3c440298bd601ac00f844d0896025a00fc351000600a402b834300b6007c0d2805d025605dc00e8767059a21e44008be70f1101ae00180ca80bb007c001805b0195007e02b800300520f8c00f8197003a00a40ca814b0e51016e02b8003005202e4134801d00b613fc284810880b7007400183e307aa025c400850d0a0215742c885790ea61f343bd8767042616dc41d405780ae000e00183ab197100660a6849c8027012c51f400381d6025c02e80830052000c22681430886004c27f81210292098423f8166802702bc3924003812e171c2f1805b185a18241bc8083000602bc563805d00261b6c18080290e2204e423e872a8027020c1bc8ac7015e017404b80290a1613fc27a8013028205e421e8121029211f40bf40138026057422481788027048c014813b0476004c38287d10f221f7c3a587e7009e0b1c2f080bf038209e419b819f17b9004e1bc848f049a0a5c31f870f0fb61fe402782c08007025c0098019027e01ac2858507000606ac04b4003812e004c00c813f00d6142c1f183db09fa15f4014805d011e02242e385e300b630b4304801f06f6073400186db1cb2059209fc0e300b9016e02e8097010600a41bc805b04ce02240718239035a0a9415183e3002600641ed806b09fa15f440440eb815e025c06485c70ed606b439240af812e03242e3805d010600a4009801906f2052c0a3814d000602bc28384ff00d61b6c133876a815f000c02e8029029a04d40a3814b012e03242e38083002600641bc80eb00d6099c3b58179087a05fc057838481d7000c04b85c70a161b3c36d40c980c60174014814b003a1ca202ec0970052007402e805700c6065413487fc80bb032404b802907c6007c18e805d05b2051202ec0c9063a025c2e383e307aa)) (q (ReplayFast.packedGroup 6 0x18bc04080bd9c660f7c243815b14d2057a056ca8d152202f2055cb4d18722b92007c00f16bd00ae0eb843e801f003c0158b6b0056014c0558b7b0057374c056802b06e2014c12280d481ef2fdc7178b991aa62bf428e80cc81ab38bc61883d0815b003c5b4402b9ba603dc007802b1aee014c1b880ad048a10ca015c02b15ca0ffc2d68d7716cd00ae20283c51aee0e8c1d28b670856136c06a802b0112123458c40f7801e2da402985fd16d22b3c06a837115e60ffc5bf8433041614746458b7c81572b4457a400f9ba6003a049cdab1c0231f2007c00f16f500ae1fe8483192e2d02007c093077a003c1bf802b02e2134420580f7159e2a340c68b7d07fa16b40558af281ef026407b402b8126003c56781f303062d240dd818d00562df20c6ca91151a38dc20184e5031a33bc579402b8ac2147c01582471a661014022826c83072b3c04c80d516fa2ca471b8e3515e5035628f86ed1a65024e00780d509a2102c20e809316e638bc23a853f10f5024e0498b7302d209c206acb73001e09a456780d503e638bc29f884d02c7220c092c31d105903560f9802f07ee0dcc6838e2f00d6148c2908125151e2d2457981bb0302060c2d58c8f16fe058c14682bd01aa083c5d0426983e6024c5678269083a2dcc7178c7f195e0492134c3c704d20e4c0088b7304e331fc5be82310d921a7a134c1f30956341c092cb4916fa06ec0c082310d3e058436440f790ce21ec09280f7110104962af85b50d861a9434984bb076a148471740f7889a0a9443940eb8b0209a45ed40ad9d722bc2007c0eb015a003c01282bb036235dc015caf30c9e2df2007c0ad01c603ac0f983cb009a0dfc0078d1d150206c4015886705020ee427e85070d1e2bcc43f887b0d4e0ffc327812500e9003e07580ad004a003c2f18a8d15e62dcc01a8cd900b22c1c5cc8d53019b082c081801e801f038c1e5800f083a0334233848708e1033621280e303e600941e585e9087610e414f82a7055603346c781b104960d445f780ff04e1003e07183cb17f611a42328a8d15222bcc5b984bf099a05340a1800f006a03dc66c8b0681d72fc4056c0eb01590a06433884d11020ee45098280815b01341bf80ad07720a941e5849d13610a062f68d730b66215418c8882815b0a94056400f8036003a056c1f3093a1a54362868f0cfa25bc14089c701b62ca44c6847308e202b4492861501da0c14174898e8503157c2f98d7313860adc5ec898c84eb1064267426d841633443914203986e0e9c711419f83e6147c1088401088e193c5d78c1318722a54709856d033e3724018833b0ce906f624581bd04d905260a484c3040509b612f85311315097e6e982750026127413680370502124c5a68b6706b2189412f426d8026127413a84931ba600dc103826d0c4a2d9c140c4931c6509b612f89cb06a22fac710868d183609b213ac0131ba612741528037164e18940d989ca8257329c316860d0255081634c843083930f4c6a540138392004c3128037091614c410080cb0c66272c49b814d110907262458685006e38cc5b340558cde2ed2009c01305020154312803703de08044b881b38c6638846de410f84220ff43128e4f03de390c5cc81b90366092413a856f152a0d4c2ef84a509be043c33a40138d0a004c1028ade802714f41028013148202f40bc405583921a145708a5100aa02f414bcbf715f50a06342803715e200dc5458a87017a09ee5fb8b0484bf272c6f88998817b080405e425184c62ce20e4c06f039108ee6678e2118f50726131823a817b03fc05e81c884771a14560848b15ca00b466c82070a622bf46c08d6908e5087e128821f0c8e18fc4ea421f84a2269431d89a0840b081401b80c91b322f041a28c9b03fe36642658dd6842f0f0413d8298840b081406441999082217c11f8850832334bc49941339782085c64d4037850200da052c0a51ac20b0a01bc133006e0ae415f40cf9d022cca007c00f019d019e1e58066822f14ec08b40af93da0fca055c1fd015500de0998a3d026619e42c48133006e0b0410f8093015e064412f829683232dcc5b18199159102be2c481330192132c10486ab015e13f40c840af8b1214ac05741918b1204cc2658209019208ec0c842c580462e5c6208bd3012905960b28b1e858710d406840cf8836033c21c42c1857e1624201852b09ca02ba15fc589019204ca15dc03f07862f4a152c48b05490ae617e8d988563256c31b864112b90a96244848d16510a866ce8100853b272c4e4863913310a666878d5105690a5e42f88810c7a221214ac8831102190c42f42919226244431a890e85172434467823f11d5015e44580570c022182144c95b117e254a140cce1026509fe4938837125224e213ec59f1436273431c899a84f717a473e427184e22c1a13cc987128608fc4bc4269869e0d2c2c1425999222da207bc36d01ed09464e589c70c7a266210fc68b0265084e13489448267374c0998259156200dc59f821315be33b464442139ba604cc01b8eb68267374c12c803704f22b141098b53040204cc5b0803716e6108423a84710c8a3832109c0371ba609e412c8ac50a560944574802d040e04cc5b08371043e084c57f809f194509e62c2852b1ba60964119809304f207b40f78abb15c2368c57d82ef03d2005c32542798b120804426427791a6) (q (ReplayFast.packedGroup 6 0xc346ee830d06272d5c14b430d98ae0c2e13182c085cf31a4720413380e204ca033c06700250b962ce8b54832f004c0cb419f84a20b94173819f057d0c2651a8e1486072fdc0f84133804e135c09942b38416040c0d1414583f2051209fc58f04be03d65fb82148097081c02540eb80260a9a04bc09701d5029615980a4802b03d400a4003827e000a17fc16d19fd049e2108126827304e431041a3992a0f940d14183832e060c17f819f058d0c066e98a8885ff374c4f742fd9ba627c217bcdd316f10bd66e989f485e7374c54142f19ba629ba176cdd3164d0bae6e98a8485d3374c53542e79ba62892172cdd314510b5e6e98a8e85a3374c54842cd9ba62a2a165cdd314550b266e98a0a858f374c56542c59ba62d12161cdd316dd0b066e98b7a857f374c59242bb9ba62d6a15ccdd3076d0ade6e98b5c855b374c52842a79ba62b0214ccdd316c10a5e6e98b68851b374c58c42819ba62b9213dcdd314b909c66e98a6084db374c5b342699ba62b3212ccdd316f909466e98b12848f374c59442459ba62bf211bcdd3160508b66e98b04844f374c57c42159ba62c1a107cdd3154108366e98afe83e3374c57d41e39ba62dc20eecdd3167d07366e98b528383374c53841b99ba62dca0d7cdd3159d06ae6e98aa6832f374c55d41839ba627ca0bfcdd3167105ee6e98b3482f3374c5a441759ba62ac20afcdd3168d056e6e98a4082b3374c56d41139ba6281a084cdd315dd04166e98af281ff374c0098b12816312ac05840f78b360a4a078c06f002503be08b82f1015e05b472c832081cf0eec6a540e3809e201a00dc4d5003502f61c38dc108e9020e07f836b03f20bbc05e831f0ba6188429d808281ab04145f940bd81fe3a1a00ac36b011a04440ac8d2d1ac239fc00a82ec80d7147c5c1405b991a0b8c69081e6807f3444694403d811a00ee10e81f9184900ce0d183e5003d00ae0fd8c7a803721c41008531046a0bbc0f4801b02da05bc11b8e59055a0a6c1a5882509820f5c30f8ba50ab9004e01583cb19ae004c0d680e30066075c61e84d11a4600ec6208d17186e00f418c82ff07ae0f642c88533021100ce6e9802b19ae004c2c8802b19ae00cc5ad8b5716bd00ce0158cd700660f2c06a803f16de016c5b9403f8a6e00ac66b83cb17e2035405e856100660dfc0268373006a0fec5cc8d5300d6082c107820d0206007c01f81af01de0f441dc85210a4605fc6c38d890182137435480e70d5903be34786a70d2e1a441b985610056335c0d783d10a42148c26e839f0bc20304073c42d035502f6577805b15e5015606d8328806700ac0128013057613e42818c0b07a631e2015c03301ce02f40158a490112004c0d680e3079a34745ac850300a9039e019826316bd02f6019802b13be292405e8012805700ac01980ad9ba62d32015ccdf006600ac0568b35079a00dc57080e716a6044c14b40ad879a082405640e7806a00dc5ae840106e2108464880730206089c07381748057337c0198b5b15c2038c0778b35004600ac5a983fb196103be0198215192102b60eb84cb0589020e6be8cf080ab08040418531015a07a2019cdd3002600cc02a80ef0026298405ec1ad0382164202ac03314be296c05e8ae501ee00dc5b38401042219e459c81ef1c8606e41248055175e0d4c1e281130002001470c8afd01e21a0429382e481ef00cc57280130b2235dc07b8b608067004c019805301df14c40418089035a038c1e68d1d16b2142c281820103d202b42f485990b423b32056c1dd039a02243178ccb1c963992019c0ef0cf20f340778037006607bc56f8b4718722cfc0898178806702f40778033006e0134210820102b602b456a415b81fe2bc463b8d1a806702f41e680ef006e00cc0ad8113844e098411a811307ba38546f6415b806e056c0878250806700dc026817b084232440af8b71175e390c0008033032d057e01b8c39173214c4100820b1b86056a077c15f002602f42c881ad01de2a0c11640ef83e603ba0afc0bd02be0354077c619048a151a06ac1f303de2d1205ecb6901aa02240718013035a0f3468e8b59152218bc05e8c1881ab03bc01b8af316fa084420086791692390c12c80d500e903be00980ef0b2105ee59f8adf18722d1a077c013035a03bc548822c81df2da45bd8b490966096201fc1f115bd004e01f8cd70025012e30e855a802700fc009804a815b02b4719403f807e060c025868516b500fe6e9803f0096060c0f1817b082a2bbc2458471083a2fdc71180ef160500fe0c18b4502f6078c20a81ef15de0efc01f802500960aec0d8848b07fe092c721847316f218e41338c8483c7012c123818302f62fc40f1424783062dbc0c1817b035f0dcc5f88aef006a2e646a98c390416040c5bc8537035e007c581405b831a016c2a441e383c637a4575417b80961a140bd41f183e200d459f418d8c3211d20c1cb57009505ee0258b5702bf098c5b240d5884205ec55940ad813e2fcc6468475016602d451182bd0d02194430340ab86d20d8c15a405596ce02ac5b0404b801e335c06a800f0a7a02b4025815f1d0201520afccdf15a22b9a056ca91151a02b4579805581120152056cbf7015a2c1a099c13319c9056e13d8af081ab003c06a803718662a7a06ac3cd16d22a34548800f01c602b45838bf715e6022401c8d1d16b2) (ReplayFast.packedGroup 6 0x2fcc11b406f807208bc11580ba8097001401c8231189a3ab4689834f017d011e1628d0702bd00b6002808b002600e45fd83c901be125428381b4800b00040168109000a004c0388158805b00040168005002605640828499008e11c2016c001006e0014164802507d20f24597802c800b0004164811300de042403981490a5e0fa40258207004a0f241c7800504b602ba039c00100de04242c7825f020901b60fc82ff00da0ad2037c00100de01c60b5810480df00040378158805732dc091807318be05b4638823900ee01c403a840517ca0d1c015811e80eb2fcc1064073806e022c0338123000e350466a826c80e300dc091810317ca041c1168007041901ae03481e280cf019c1538263035d019e10282c700ce34442384067891606ba02dc0171ab101662108296808f00042108280806b075473340318c8a26d2016c0b1071d00ae14f82ab008e085a014c24508420f3440781d709960a1c6208d37016d00160a483c9004a206467a83e90096308c0028144803b03ac03782a6803702841ba400584aa1712000c005003a0004038823900ce00ac0cf801b005100ae0028cb5003900a600e8005152a0004086401d80ce0004176810b00ce000417680051d260962002c067003a0004176800504da0adc2108c910956096424c8d4708ee0bdc30982070d75007603b8001005609440148001006a0074002828d19720ae434b8657084200c2014c01d000206ac16581db079a07e401683310046073c0e98169031e39246c782e701860864014402d880200b403981031952068a016c001000a0a341b8840103a2027c005816100ea082c6718c4b057e1474588402b80560014016813f060500b601582350416356a015cd39000a01ac6ee401d803a00040158e3504a100ae016806700022ebc015401d80b2001405a8001051a035c2008071009a024400e8ddd0b1e07ec0168b7f04de014202cc001003a38d415f858f03f6108405e401d809a019c0008e3500b20bb2002c01d000a000404a805b080212340858b830ace356a04accd7035500760338001005a007404a809b01ae02cc0af82b703760142059c001000a007404d806700e2332406a801b03e1026e03382ed1992094204ac01d000a019c099401d99aa00160028001057e025400e82ba812b019c65a82f6803b001404a82c705e629fc033801c812b000471a82be800b001402dc06700020bb402d8e3504d1016e033800105da0354116807100b6025404d8d0b03c5026e1e481c90405016e033800105da356c5c1820b0a3a325202cc0710002024420080590202026a02cc1ab190e0acc5bf400580b2016c200800500e602cc03a4005800a04a2059c1030002040410581a280b7000428f8b83033d0166000807100b6016404a809b8da604a202cc06701fa31cc00e815b152e0b4200ec1f9004a0f1c02c801d00db086c722401d83f20bfc0ed806d05ce34d472083670bee10fc17080170136096c00e405b8a3e000403880910da634ca015ce3505d9000607080b30056335400080d903f20bcc09182390ae61004643810316fe082c00f805b046d0386059802b01b2000401680ef175e0382077c0b301b2100400080ef19320aea077c00101b205c401583c700ce00b40388d01175e0ab405840e1857628f40bd40b381b202cc54b80d9080200040158c8702062dfc10583c7003e0ba401384d1049902ce06c84010002321c0818b7f0416007c07a402b805602cc07082730615038606c80011992315c15d40b3805600ce1898ddc805703642008001190e040c6648b7f041602cc056802b05c6323401982448167000406c8cc9084238cc2458b5f0b1e02ca06cc06700022fdc6748545045a082c081801e816b0c34136401f85de03e400f40b190e20804298842501b202c407084c3095205bc18440b1840214c4213861d022e03bc0b6824f0525000607880b50162000415383e905fa0bd401b80710a62080406c810f099232ec1c88011061200441c5811703ed043e100853107d20e3c00881e905de2fdc10740d9840214c41f48e2b015e099205ac0f100020f1c15340b1816215840b280b500de03640ba81f5178a06ba06cc001016215840b2806f18e60a9a05ac0b10ac2059403782c68163019c0b2806f04d10006078800104e602c416340b383f602f2058c00101e20dfc2c7825f035d00060cb80d9021e0dfc186807103fe05a42988d030166084420080750002108464880b10169043e1bf830d02c9036605980f102ea043c0d740b381660364037819681b30dfc186826881670dfc1868239002609a2018c001006202cc05a82bd01b10596009818304d1039e17b800705850336176800702c9020e762829880cf020c01b80cd046e039c18680671b460b1a174cbf7044d03365fb808316ae0852041c0e70106004c01b82e9058e0ffc06642e981060c341e380e700260814174840309ca2e746768cac85d3039c0418013040a0c64066c53716fe0334643420596ae06ba041c0e7006e020a073c037064e0ba401b830d1c6a0b1c102840301cd0ba61748037064f0afc178cb57048d0ba601b82e9040a342c16142059a160812174c30d004a0f24694841d03920e3a102cd29091a042c1ff82f105d23414211841f08e60014018861508663a6c2908204863f07bc162431980e20fec618430d806e)))) (q (q (ReplayFast.packedGroup 6 0xee1528b9b05e100e6000844b15450016000803d0009001e34680070c8a19044d040079346191c4e94005800200142c781bd0056091a002c001000e0114002823900ee0d841b380390076011c02584e9183d012e00080cd00d20282023c001012a0ad462e83dd0146059c04d40458122000201dc257007500e6000823900ee020c0238405008a088410b4007800200142c6869f17c2001c12e8cb2800f02e400040058002001c2c682a5000a091c06682ed078236ac1fe862504cd001600080070b1a163c002849d007234a460f83c1083a331201cc001017e01aa003c0010096001424e823900ee001c71b8c1f078236ac21b84e9007218cc15a85f708d2107410f8d29048d00e6000823900ee0a6c11280ce800f000401c81b9000e02da01cc04b000a0a9424e823900ee06f401c821f0d1a2fac1728b950c0602bc15585d10ced00e600081bd009608e403b85f500722f84049862d172202bc08d85a9014d024e2968be10bee012c2d2846d0c16026c1118439013a000404180cd0472024c03480b2813b0004305823900ee101c636862b09ce0252049c001078e13ec0148c6d0162033201cc0010bea12740de82a5012626c41e383eb053a04e420380388127000424e82a5000a22ac0458067009e254443984fd04a615fc05a40058002087415280930b1a163c04e8259000a0bda04ec093013a02ec1fe862508560a9424040bb8002001c2c7858d075201ac06640938002022c04e80bb0892024c22e8dab016b02d405fc007014102ee152849d0d1a087c5ca82ab053603a204ec09d016f2a4c12c409d8002091c0698007013a06e205ac001019a06e40de806a816700046d582a5093a0bb417b82eb0602096430c8981133a26fc4d981e306ae0cb41cb842f0cce27140ce84fd12a9024e000808b05be012c11c8077080e024c074406b800201ac04140b18002020c034805d03c502be00085af1876138c636405d8002022c02e409380020a7c155811901f5011e000808305ee011c1e083fd0125028600081e31c5e147464f409b8002046474840958002317407d404b8002012c00381950599024602580070599020e073800080eb20840718814807700ec0004065915e22b431c88a2804700042038cac800b1864239400180022d5c0024001804601d4032800080eb340420e8ca5000901960328e3280e706ec66640719b3205e2037c1af000603c4123406180c2191431f895e8027004c24582c100ca101c202848b04b231fc0dc4013854a01bc00983dd00e209841994071891600dc12c806f16be019c0328405037200bc1f68bf308f638bc1cd839f158e159414b8a3d19a605e2037c065080a00dc072848d019901962458004807300e40664061929618dc4a440519136246402788ce8007019c00a800280973a040e040399a7200a2016c275004100a61468009002b107469440098066000400a828d00121de412240098012000c15380ad04022af46cc8029037605fa014cd9918f605fc1058bb6802b002401480ac801300040168009051a01a40158ddc801300b401c8ddd0002023400a824507fa147c0008c7f0106002201cc0e50001005601680151bba32dc0004015800201a41468271002a000201ac537189500b61368003054e000401680d7051a3204081811117e60912016c003054e09b401680510d1605fc119829906e605cc04f8a93048900b6136802f04660a62014c1230002000c11c8099005a07b40f781f302fe377429880cb099600a401a82a106de207a016c123000608e404c82a7000200b46ee80390096080411c84a1107a077c16d80d71015012e02580290485012e65e8ddc807300b46ee8003054e06ec0bf8029197a0922016c003054e048c11c80990002035c01c8bc3053200bc028804b047e00b2025c00117860a64091812d020627ac63f826c8073082c016ce5b052d00a61ac829680030004140402380020422002c0010209000e0168003000a3134081808b006e277c0568013051a3a4c14b40038046001404580130202012c011802d00520014045801304e2000c0bf826d00de0bbc0f78271000a022c009828d04f600e429882010942032c0f48d3502c20044098861300c212ac090818080c314c4177820103d2004400280391cd6155c0cd80648007000c0804029800a022c011801313be018469c802906610186025802303de0014045801302020e744ef85310402108442384750336184c73540298a620a82011c02d004609b4025800500c20914138800302fe07bc014806f9bba2a5c14b4029840208d4622807b102d008e030804b000a277c1008023046a311403d8a42804700144ef802d084223640f78227004600a2030c04b000a022c009806f13be049c141820100c101be016809f000a022c00980ed0519012e002808b005a02b4002808b1a7203fa023c48d057d00b65d8802d000a0d54012808b19ae0f2c1c7839307a60f64255806f02f60b140f9804b008d01be2558cd7000a0d54012808b007201bc15682bb03ea01c41188d1303d602fa038c0050116335c15d8d07056d01be0f7804b0956001401c80711a0e0b340378087020601d405d816d185e0084079807280eb040c002811b00e72fcc1164071800a00e4179806f010e040c039811b00e101ce081800505e601bc01c80bb02da30bc01080f300e3) (q (ReplayFast.packedGroup 6 0x6ec030401d84be00ca00bc017013e13d40144017800200740348065008e051c0a680eb00b600bc2848016808f00fc0358047051602345e0820100a9011e2f18001008e01fc03c808503c2037406d82d302ba0d7402b81fd0886017404881a119cd0196032801c80d301d4000801507be011c034807b06220bec0f340758002055c24e406987be080405e8080802b01a42f182d9002a01d4042800100f2052c06b806b01aa017403d85310402020427f84f50bea12a47358c088103097c1f4855a80f7023449289350c6e24da03ac0cf00d721c45ab8a7e80d3178c15582a3055202ac032c04d0001001616c8004802f013c00b405782d207f405640318132254200bc017132a03a44cb4017802e26cc31f89bc802f18e4018401585b20202009c2b1051100062458001002600540328017109e205c424814f108a18e42394017806e37c45f0806b0c66329c5f583d305363994190855b01862f62009c03f002e015c0f78069105a01941b180a5035a01ec2f1850b0a1201d40aa813d1ac2209c00980c480f720bc46086b7061e206a034c01700ae20cc01f881f105a090431e80a71029015e00a8037000231da00bc065002a005c0348369002a00dc14d8633007e219402b807b110a140c167887d02fa215a02bc03f10ca221403d850b00ae222418d86b710ad005e0328017002a00dc0528001007e034c11d806910ca221403d850b00ce126c02b4069806e00fc0f7848b0c4a11c40af841d084228f4004401780ca005401b8df1029e04dc000831505f602c403480171b0902c600a80010026397473284ff0239019600a8037000200fc058806509320d6424e882710ba0c546f8811d05b2033443980bd89fe3992058c001007b12741528848802b2d5c0008015011a0bdc312888517c2388465381e6802b005400b80b0800300f44168201011a02c40418001002e0be4183802317c213d402b40a78a1620ba01ec201007a01f61828001800202c201ec01d00660234188803d0179007605280cb08e638cc30c801d08e201f401280a703c9032e05282a4807b049414a803f093a115c226845b0196066401e80831c4206940b140cb85ba141c1c9838d17fa00341e98067010a028a05ec85f02c61914439405987a6243402c8083013e02845f0800080b301641f4800f007e0f6405e8965019618cc4d281f30c4a0bda05ec90d00b20fa4007831d060a217c1ec83d3026a05340758e21186a021a02cc3eb04be0a5c02c8201017903ae075829d0c8a18fc4eb40eb853a269431b89a281d318dc4c940e797c20272072c2cf00cd038e0a5800a819b0334040403b820600ea068c9850d6e268205fc2cf030e019a04cc9470c8a256203dc24110850136026809880cf013403d405f80be019a053c3c900cd02960788066804b0094033406d80da019a02ec05d0149025604b8d1280cb0a0c01f401f80ca007a049c04318a9024602080d08117025c2c04035812e15f2014c0970069007600e80288113020c621407d80060afa035c0c71c4201aa01fc03f1c66122c05f403f807e022c03e80890122037c04a409196ae02fa03ec09100fa0252048c0931a02107465280be80fb024c05380910a3e0ff46998bf306e6040c03e80af04160ef476b80ba814f029c0708088814f00fc04580650106007a01fc03f091a00dc04a84730c3202fa01fc093007e024c1e38091012a147c001804d0246026424683fd1c5e029c03e406180c20b1203bc41d194900ce029803280c301dc0bc81f30a91016e03082128003016c00040e18d960002002c00517d9037e3bc8000801f001400740dd81ba000206cce9f0001032e065800081af00140bb40d598b20002069c4a10001033e07d8000819b0a3c00040c591be0002061c00510d902fe0028b5e81770e9400040b9800200144f540b79b560002029c001000a014a05acc1f000102ce71b80008163300400040af98fa0002056ce0f0001029e70180008147375400040a199a2000204fc69f0001027636080008133001404c409b971a0002043c087000101e603c80008087010c00040418082000204bc4070001025600282ba812700140564091800a0ada046c0050b21022e0028250811300140f8408584560002041c23100010206002836e80ff08bc000407d800a073203dc00503bd01de002817a80db0224000406b810a0002034c08100010196088800080bb0454000404b80f60002023c07d000100f6406885b009e20fa01acdfb000100be032802f11621914453402f8c6e18fc452402b9c22000200acc490001002e13e800b0c8218ec32389aa8017002c31f864513b1002e4d386371351001600080150c9a000400a8ba7000a000400a80e5000200541b5808d047201dc179821d04d6072c0ec8bff010a01fc1ef804100d90016002837303c6002c0ee81f5178a06e2005c01504e631cc14c4005800a3ae40f140059d720004002808b00ce00bc116809f191a38bc00582e30a3a058469240158002001400a81d1005603347688be48057000400280150d96074200ac0011a560014015822d1c6e083402e8029078e0fdc0458067005e16341148407047201dc29b8bb309b600d41cf801708562e3401e8097018a0054251402b800201a4002802b046e011c160402b80560002023c3fd0c4a124c24240459d5a000201ec29f1a3d) (ReplayFast.packedGroup 5 0x1c002800100da05345f0832506460b3c05f818717b206a42884009800a06c4004808d007e005c125802b063d005e01f81f304950026004848b133100262438009083a11c2004c0530012005c000801907260e3401280590099006600280010a0e062c50e802f199e0064191402f8a0e062c01f81b1005e082c5db80d0805f025c000802f071e0f64279808a805f003401280a30099005e0298017003b0f1c2258008802f0014287800680270aa40d3808b0c65001600b800100ca00e41e38005003a023404b80b30026052c0a3814d001611a42338579084a10e402080a0802700bc0008065007e0014022801304fe011c0ab82410ad5011601c801d011a00bc5f08088807300bc00b800100ca00fc002804b029a055c1e38191051614642bd8c76805f080400b8005078e011401c81ad011a00bc04b804f00a215d4315851707120122028c065000a0004071827e809f0004032808d007e00140a6814301ce004c023823f009e145c2bb88ed107223ba027c4ed005100e600b83c70002019401f80050a32146c02584bf029a055c01c819117160a2a022c065002e08041e3800100da0114025814d02a60142025c065000a0004003814b08bd011600b83c70002019400281ad011a024c022804b08d2051c6b0813b04fe0d2404e404b8a6e020c04b80010286028c04e800d17c202541c9402f878e1074212802f011a07140c682f2805f3044637851a803b005c03b8d00802f00cc00b8201006e08ec009c06500020014009814d0a26234200bc01700ca0014000801d008e052c017404780ca0014000829102ae09fa00ec017003a176c000806500da00fc0db81bf006600dc0028ccf1c4237c406386330c5a02bc15585a5032610e401888fb121622dc0e380c110c500c60a3814d08c500760008065003a00cc01b8005006238846f880c70c6618b4057890f055616940c98147029a10e4047403180ca0014000803102ae052c13f403180ca0014000890f005f0534005401780020194036803f037600141a88241047e005c31186390c7a002c0a68938802f0d440008065007e00cc01b8005002e190c35b802f1c42002c0a6893c805f2584477831704f1005e1a88005002e00bc7108645130500be03280050002005c71088ed029a25fa00bc065000a0004005814d127500160008017005e0504002402f8002005c025803f00ca01b409d8143026a0a2c284802f0062013c13b88c88063227c44a8645112d00be48d89090c8a245200bc017005e00dc0d9402f802e2f8404e800100ca00cc0368017007e18cc3168e21011a37c415483c70b4602bc275851509561344023814d0062))) (q (ReplayFast.packedGroup 4 0x4003814b02ae002c13f8065000e0d8c000814b02ae050400282d50bca37c45dc80970b4e033c2bc845e8017002401984d1000a009c003850f0a1613f41c883d307b2002c06c8df0801701940038001028201b401a80148013002c0008065000e05440ab806d000a0b5403382af035202d4004850d0a160e0c5fc4009800a001c16a800100ca01b403381a70282010c04383df0011002e000800700ca052c01b8df102ae0014064850b04fd001e032800b000e00dc12f80111a02329c50e844d01d5002e0098007006e0014000850d09f2142c05d800d002e082400c800b02a605341948189030a037c5e08079005a0084054846480330004319862d18ee0aac2d28193087200c200bc0050a16001c01b80170032333c319862d06420a6c07b4019800201b400380050016053419480d301c9005e1008006801b0014281850b0a1a001c01b800107d2340451e83910256018c006800b029a07840514013800e00141ef80110a0608047324011800e00264c5825e800f01dc00280070a06143404684f900660e4c00880290af2008a003c033007e00241ac80050002001c16e85070a1e13f400b806d00ee2ff41c9838d00ce00341e983d9034e02840458013014601ea00bc0330002013415f805f025e0632003c00900a6070c003801d093a) (q (ReplayFast.packedGroup 3 0x2600082970002000c002803f19720eac6488cdb0842001c7278371006e11d42dd82d704b206e469980b71c1a36fc215801a800f0004002800701060b04004803b0171001e0008006800b00040374003800a000c091804d0002002c29e8005024612741528d2b1a5204c410a8423047a0bbc42c400b800200fc0028123058207cc007849d054a00f4046807d104d001e046800e800b001400380098002003c046808301c2007c10a4007800200fc05280df042a32341718071000e07bc0394007840231ea002c24700030a140008005000e0b54032806d0282055c0a580090016019c02181a7013637c403d400b80ca) (ReplayFast.packedGroup 0 0x2000c0038009000a00fc51e8e0d02f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21090 : (runProg 6 (evenMask 217) (s21090,get4 s21090 0) p21090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h46 h47 h56 h70 h74 h85 h94 h104 h108 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u14 := (R u46 (R u10 (R u6 Z689 6) 10) 46)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u134 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u14 14) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have good : Claims4 f s21090 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z6122,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,(R u37 Z1974 37),(R u57 Z3118 57)⟩,⟨⟨(R Z348 u69 69),(R (R Z4898 u8 8) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6619 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R u47 (R Z2403 u45 45) 47) u175 175),Z3593⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z5132 u14 14),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u94 Z1532 94),(R Z7369 u128 128),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u116 Z2685 116),Z4084⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5570,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,Z1726,Z2855,Z4444⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4758 u8 8) u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1180,Z6312,Z1180,Z1180⟩,(R u46 (R u10 Z2135 10) 46),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4979,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1382 91),(R Z6771 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u57 Z2493 57),Z3775⟩,⟨⟨(R Z775 u111 111),(R Z5165 u14 14),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u94 Z1548 94),Z7458,(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u37 Z2706 37),(R Z4168 u14 14)⟩,⟨⟨(R u27 Z951 27),(R Z5747 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,Z1812,(R u121 Z2937 121),Z4528⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4795 u8 8) u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,(R Z6372 u104 104),Z1212,Z1212⟩,(R u108 Z2254 108),Z3276⟩,⟨⟨(R u27 Z531 27),(R Z5073 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R Z6840 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2571 116),Z3861⟩,⟨⟨Z811,(R Z5323 u56 56),Z811,Z811⟩,⟨(R u91 Z1585 91),Z7536,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2771,Z4264⟩,⟨⟨Z1010,Z5829,Z1010,Z1010⟩,(R u116 (R u108 Z1852 108) 116),(R u57 Z2954 57),Z4592⟩⟩,⟨⟨⟨Z184,(R Z4856 u8 8),Z184,Z184⟩,⟨Z1243,(R Z6540 u104 104),Z1243,Z1243⟩,(R u108 Z2271 108),Z3512⟩,⟨⟨Z608,(R Z5102 u14 14),Z608,Z608⟩,⟨Z1446,(R Z7110 u104 104),Z1446,Z1446⟩,(R Z2619 u52 52),(R Z4008 u8 8)⟩,⟨⟨Z830,Z5429,Z830,Z830⟩,⟨(R u94 Z1634 94),(R Z7733 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2806,Z4348⟩,⟨⟨(R u85 Z1070 85),Z5982,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1898 101),(R u57 (R u27 Z3015 27) 57),(R Z4660 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4735 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 Z1139 94),(R Z6139 u104 104),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2016,(R u121 Z3138 121)⟩,⟨⟨Z384,(R Z4902 u8 8),Z384,Z384⟩,⟨(R u10 Z1321 10),(R Z6623 u104 104),(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R u47 (R u46 Z2437 46) 47),Z3616⟩,⟨⟨Z729,(R Z5138 u14 14),Z729,Z729⟩,⟨(R u94 Z1536 94),Z7401,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u116 Z2690 116),(R Z4108 u56 56)⟩,⟨⟨Z923,Z5616,Z923,Z923⟩,Z1755,(R u116 Z2886 116),Z4464⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R (R Z4762 u8 8) u14 14),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1184,(R Z6319 u104 104),Z1184,Z1184⟩,(R (R Z2168 u74 74) u110 110),(R u47 Z3221 47)⟩,⟨⟨(R Z455 u74 74),Z5020,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1387 91),Z6790,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2537,Z3786⟩,⟨⟨Z787,(R Z5176 u14 14),Z787,Z787⟩,⟨(R u94 Z1552 94),(R (R Z7467 u104 104) u128 128),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R Z2722 u21 21),(R Z4184 u14 14)⟩,⟨⟨(R u91 Z971 91),Z5751,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1817,(R u121 Z2942 121),Z4544⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4806 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z6456,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,(R u108 Z2259 108),Z3337⟩,⟨⟨(R u91 Z548 91),(R Z5077 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R Z6855 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2579 116),Z3873⟩,⟨⟨Z816,Z5371,Z816,Z816⟩,⟨(R u91 Z1592 91),(R (R Z7545 u104 104) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),Z4284⟩,⟨⟨(R u116 Z1019 116),(R Z5848 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u108 Z1859 108),(R u121 Z2974 121),(R Z4608 u56 56)⟩⟩,⟨⟨⟨Z190,(R Z4867 u8 8),Z190,Z190⟩,⟨Z1247,(R Z6566 u128 128),Z1247,Z1247⟩,(R u108 Z2275 108),Z3540⟩,⟨⟨(R Z612 u74 74),(R Z5110 u14 14),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z7137 u104 104),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,(R u116 Z2630 116),(R Z4028 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5462,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1644 94),(R (R Z7747 u104 104) u128 128),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2824,Z4368⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5993,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1937 101),(R u121 (R u91 Z3041 91) 121),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4750 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,(R Z6166 u128 128),Z1158,Z1158⟩,(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),Z3155⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4908 u14 14),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1344 94),(R (R Z6628 u104 104) u128 128),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u47 Z2444 47),Z3653⟩,⟨⟨Z752,(R Z5146 u14 14),Z752,Z752⟩,⟨(R u94 Z1540 94),Z7425,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u116 Z2694 116),(R Z4124 u14 14)⟩,⟨⟨Z931,Z5696,Z931,Z931⟩,Z1761,(R (R Z2909 u104 104) u128 128),Z4488⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4766 u8 8) u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1190 85),Z6339,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2194 u44 44),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),Z5056,(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1391 91),(R Z6798 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2559,Z3830⟩,⟨⟨(R (R (R Z801 u8 8) u14 14) u144 144),(R Z5184 u14 14),(R (R (R Z801 u8 8) u14 14) u144 144),(R (R (R Z801 u8 8) u14 14) u144 144)⟩,⟨(R u27 Z1560 27),Z7502,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2736 85) 101),Z4224⟩,⟨⟨Z989,(R Z5770 u56 56),Z989,Z989⟩,Z1825,Z2946,Z4560⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z4822 u8 8) u56 56),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1232,(R Z6464 u104 104),Z1232,Z1232⟩,(R u108 Z2263 108),Z3434⟩,⟨⟨Z560,(R Z5085 u14 14),Z560,Z560⟩,⟨(R u91 Z1423 91),(R Z6882 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2583 116),(R Z3976 u8 8)⟩,⟨⟨Z820,(R Z5399 u56 56),Z820,Z820⟩,⟨Z1606,Z7650,Z1606,Z1606⟩,Z2794,Z4304⟩,⟨⟨(R u116 Z1028 116),Z5852,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u165 165),(R u121 Z2978 121),Z4624⟩⟩,⟨⟨⟨Z300,(R Z4883 u8 8),Z300,Z300⟩,⟨Z1251,(R Z6572 u104 104),Z1251,Z1251⟩,(R (R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46) u174 174),Z3572⟩,⟨⟨(R (R (R (R Z643 u5 5) u14 14) u45 45) u141 141),(R Z5114 u14 14),(R (R (R (R Z643 u5 5) u14 14) u45 45) u141 141),(R (R (R (R Z643 u5 5) u14 14) u45 45) u141 141)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z7150 u104 104),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u116 Z2676 116),(R Z4040 u8 8)⟩,⟨⟨Z883,(R Z5505 u56 56),Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7774 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2831 u56 56) u183 183),Z4396⟩,⟨⟨Z1108,(R Z5998 u104 104),Z1108,Z1108⟩,(R u47 (R u37 Z1960 37) 47),(R (R Z3076 u44 44) u52 52),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4754 u8 8) u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1175 85),(R Z6263 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u121 Z2100 121),(R u46 Z3172 46)⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4916 u14 14),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u91 Z1378 91),(R Z6710 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u46 Z2451 46),Z3718⟩,⟨⟨Z761,(R (R Z5153 u14 14) u56 56),Z761,Z761⟩,⟨(R u94 Z1544 94),(R Z7445 u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u116 Z2698 116),(R Z4148 u14 14)⟩,⟨⟨Z935,(R Z5734 u56 56),Z935,Z935⟩,(R Z1786 u163 163),(R u121 Z2930 121),Z4508⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4780 u8 8) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z6362,Z1201,Z1201⟩,(R Z2222 u111 111),Z3268⟩,⟨⟨Z512,(R Z5065 u14 14),Z512,Z512⟩,⟨(R u27 Z1395 27),Z6820,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2563 u52 52),Z3839⟩,⟨⟨Z807,(R Z5190 u14 14),Z807,Z807⟩,⟨(R u27 Z1570 27),(R Z7523 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2745 85) 101),Z4244⟩,⟨⟨Z1000,Z5782,Z1000,Z1000⟩,(R (R Z1844 u44 44) u52 52),(R u57 Z2950 57),(R Z4576 u56 56)⟩⟩,⟨⟨⟨Z172,(R Z4842 u8 8),Z172,Z172⟩,⟨Z1236,Z6536,Z1236,Z1236⟩,(R u108 Z2267 108),Z3477⟩,⟨⟨(R Z590 u44 44),(R Z5093 u14 14),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1427 91),Z7073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2592,(R Z3988 u8 8)⟩,⟨⟨Z824,(R Z5413 u56 56),Z824,Z824⟩,⟨Z1626,(R Z7659 u128 128),Z1626,Z1626⟩,Z2802,Z4328⟩,⟨⟨(R u116 Z1033 116),Z5872,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1892 101),(R u121 Z2982 121),Z4644⟩⟩,⟨⟨⟨Z332,(R Z4888 u8 8),Z332,Z332⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6598 u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u47 Z2388 47),Z3578⟩,⟨⟨(R Z668 u69 69),(R Z5124 u14 14),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1528 94),(R Z7312 u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u116 Z2680 116),Z4060⟩,⟨⟨Z896,Z5519,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7815 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2841,Z4412⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),Z6022,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,(R u37 Z1970 37),Z3105,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4728,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u94 Z1132 94),Z6130,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z4899 u8 8) u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6620 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R u47 (R Z2404 u45 45) 47) u175 175),Z3594⟩,⟨⟨Z724,(R Z5133 u14 14),Z724,Z724⟩,⟨(R u94 Z1533 94),(R Z7374 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u116 Z2686 116),Z4088⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z5584,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,(R (R (R Z1734 u2 2) u38 38) u162 162),Z2856,Z4448⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4759 u8 8) u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,Z6314,Z1181,Z1181⟩,(R u46 (R u10 Z2136 10) 46),Z3211⟩,⟨⟨(R u65 Z443 65),Z5005,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),Z6779,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u57 Z2497 57),Z3776⟩,⟨⟨Z777,(R Z5171 u14 14),Z777,Z777⟩,⟨(R u94 Z1549 94),(R Z7460 u128 128),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u37 Z2708 37),(R (R Z4175 u14 14) u56 56)⟩,⟨⟨(R u27 Z954 27),(R Z5748 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,Z1813,(R u121 Z2939 121),Z4532⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4798 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1222 u8 8) u152 152),Z6390,(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,(R u108 Z2255 108),Z3277⟩,⟨⟨(R u91 Z541 91),(R Z5074 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),(R Z6847 u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2573,Z3862⟩,⟨⟨Z812,Z5350,Z812,Z812⟩,⟨(R u91 Z1586 91),(R Z7538 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),Z4272⟩,⟨⟨(R Z1011 u52 52),(R Z5839 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z1853 108),(R u57 Z2955 57),Z4596⟩⟩,⟨⟨⟨Z185,(R Z4857 u8 8),Z185,Z185⟩,⟨Z1244,Z6558,Z1244,Z1244⟩,(R u108 Z2272 108),Z3515⟩,⟨⟨(R u108 Z609 108),(R Z5103 u14 14),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1447,Z7128,Z1447,Z1447⟩,(R u116 Z2621 116),(R Z4012 u8 8)⟩,⟨⟨(R u1 Z833 1),(R Z5439 u56 56),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u94 Z1635 94),(R Z7740 u128 128),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2817,(R Z4356 u56 56)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5989,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z1899 101),(R u121 (R u91 Z3029 91) 121),Z4664⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R Z4736 u8 8),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1148,(R Z6140 u104 104),Z1148,Z1148⟩,(R (R (R Z2033 u8 8) u38 38) u168 168),(R u121 Z3142 121)⟩,⟨⟨Z385,(R Z4903 u8 8),Z385,Z385⟩,⟨Z1322,(R Z6624 u104 104),Z1322,Z1322⟩,(R u47 (R u46 Z2438 46) 47),Z3619⟩,⟨⟨(R u47 Z733 47),(R Z5140 u14 14),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u94 Z1537 94),(R Z7403 u104 104),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u116 Z2691 116),Z4112⟩,⟨⟨Z924,Z5618,Z924,Z924⟩,Z1758,Z2889,Z4468⟩⟩,⟨⟨⟨Z88,(R (R Z4763 u8 8) u14 14),Z88,Z88⟩,⟨(R u85 Z1186 85),(R Z6320 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2170,Z3252⟩,⟨⟨(R u10 Z463 10),(R Z5038 u56 56),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1388 91),(R Z6792 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2541,Z3789⟩,⟨⟨Z796,(R Z5177 u14 14),Z796,Z796⟩,⟨(R u27 Z1554 27),Z7486,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2729 101),(R Z4188 u14 14)⟩,⟨⟨(R u91 Z979 91),Z5752,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1818,(R u121 Z2943 121),Z4548⟩⟩,⟨⟨⟨Z139,(R Z4807 u8 8),Z139,Z139⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z6458,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,(R u108 Z2260 108),Z3339⟩,⟨⟨(R u91 Z554 91),(R Z5081 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R Z6860 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2580 116),Z3875⟩,⟨⟨Z817,Z5372,Z817,Z817⟩,⟨(R u91 Z1596 91),Z7643,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2784,Z4288⟩,⟨⟨(R u116 Z1022 116),(R Z5849 u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u116 Z1860 116),(R u121 Z2975 121),Z4612⟩⟩,⟨⟨⟨Z191,(R Z4876 u8 8),Z191,Z191⟩,⟨Z1248,(R Z6569 u104 104),Z1248,Z1248⟩,(R u101 Z2320 101),Z3564⟩,⟨⟨Z618,(R (R Z5111 u14 14) u56 56),Z618,Z618⟩,⟨(R u94 (R u85 Z1475 85) 94),Z7142,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2646,(R Z4032 u8 8)⟩,⟨⟨(R u65 Z866 65),Z5463,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1646 94),(R Z7767 u128 128),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R Z2827 u56 56) u183 183),Z4380⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5994,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R (R Z1957 u70 70) u104 104) u110 110),Z3052,(R Z4680 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4751 u8 8) u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u21 21),Z6234,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u57 Z2067 57),Z3158⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4909 u14 14),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1357 u74 74),Z6702,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u47 Z2445 47),Z3656⟩,⟨⟨Z753,(R Z5147 u14 14),Z753,Z753⟩,⟨(R u94 Z1541 94),(R Z7426 u104 104),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u116 Z2695 116),(R Z4128 u14 14)⟩,⟨⟨Z932,Z5710,Z932,Z932⟩,Z1762,(R u57 Z2915 57),Z4492⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4767 u8 8) u14 14),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,Z6342,Z1193,Z1193⟩,(R u108 Z2198 108),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R Z5060 u14 14),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1392 91),Z6804,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2560,Z3833⟩,⟨⟨(R (R (R Z803 u8 8) u14 14) u144 144),(R (R Z5187 u14 14) u56 56),(R (R (R Z803 u8 8) u14 14) u144 144),(R (R (R Z803 u8 8) u14 14) u144 144)⟩,⟨(R u27 Z1564 27),Z7503,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2738 101),Z4228⟩,⟨⟨Z990,Z5772,Z990,Z990⟩,Z1831,(R u57 Z2947 57),Z4564⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),(R Z4831 u8 8),(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨Z1233,Z6482,Z1233,Z1233⟩,(R u108 Z2264 108),Z3436⟩,⟨⟨Z565,(R Z5086 u14 14),Z565,Z565⟩,⟨(R u91 Z1424 91),(R Z6883 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2584,(R (R Z3979 u8 8) u14 14)⟩,⟨⟨Z821,Z5400,Z821,Z821⟩,⟨Z1615,(R Z7652 u104 104),Z1615,Z1615⟩,Z2797,Z4308⟩,⟨⟨Z1029,(R Z5869 u56 56),Z1029,Z1029⟩,(R u101 Z1889 101),(R u121 Z2979 121),Z4628⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z4885 u8 8) u56 56),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1252,Z6590,Z1252,Z1252⟩,(R (R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46) u174 174),Z3574⟩,⟨⟨Z656,(R Z5115 u14 14),Z656,Z656⟩,⟨(R u85 Z1487 85),(R (R Z7151 u104 104) u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2677 116),(R Z4044 u8 8)⟩,⟨⟨Z885,Z5506,Z885,Z885⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7775 u104 104) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2834,Z4400⟩,⟨⟨(R u6 Z1111 6),(R Z5999 u104 104),(R u6 Z1111 6),(R u6 Z1111 6)⟩,(R u37 Z1961 37),(R (R Z3077 u44 44) u52 52),(R Z4696 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4755 u8 8) u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1176 85),Z6282,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u121 Z2106 121),(R Z3180 u30 30)⟩,⟨⟨Z406,(R (R Z4917 u14 14) u56 56),Z406,Z406⟩,⟨(R u91 Z1379 91),Z6734,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2455,Z3721⟩,⟨⟨Z764,(R Z5155 u14 14),Z764,Z764⟩,⟨(R u94 Z1545 94),Z7450,(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u116 Z2699 116),(R Z4152 u14 14)⟩,⟨⟨Z936,Z5735,Z936,Z936⟩,(R Z1787 u163 163),(R u121 Z2931 121),Z4516⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4783 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z6364,Z1202,Z1202⟩,(R u108 Z2250 108),Z3270⟩,⟨⟨(R u27 Z518 27),(R Z5066 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),(R Z6821 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2565 u52 52),Z3841⟩,⟨⟨Z808,(R Z5191 u14 14),Z808,Z808⟩,⟨(R u27 Z1572 27),Z7528,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 (R u85 Z2746 85) 101),Z4248⟩,⟨⟨Z1001,(R Z5785 u56 56),Z1001,Z1001⟩,(R u108 Z1846 108),(R u57 Z2951 57),Z4580⟩⟩,⟨⟨⟨Z173,(R Z4849 u8 8),Z173,Z173⟩,⟨Z1237,(R Z6537 u104 104),Z1237,Z1237⟩,(R u108 Z2268 108),Z3479⟩,⟨⟨Z596,(R Z5099 u14 14),Z596,Z596⟩,⟨(R u91 Z1428 91),(R Z7074 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2594,(R Z3992 u8 8)⟩,⟨⟨Z825,Z5415,Z825,Z825⟩,⟨(R Z1627 u30 30),(R Z7664 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2803,Z4332⟩,⟨⟨(R u116 Z1034 116),Z5907,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1894 101),(R u57 (R u27 Z3003 27) 57),Z4648⟩⟩,⟨⟨⟨Z334,(R (R Z4890 u8 8) u56 56),Z334,Z334⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6600 u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u47 Z2389 47),Z3579⟩,⟨⟨(R Z669 u69 69),(R Z5127 u14 14),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1529 94),(R Z7335 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u116 Z2681 116),Z4064⟩,⟨⟨Z898,Z5529,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7816 u104 104) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2850,Z4416⟩,⟨⟨(R u85 Z1125 85),(R Z6026 u128 128),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u37 Z1971 37),(R u57 Z3106 57),(R Z4712 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,Z6134,Z1134,Z1134⟩,(R u101 Z1997 101),(R u121 Z3136 121)⟩,⟨⟨(R Z350 u69 69),(R (R Z4900 u8 8) u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6621 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R u47 (R Z2406 u45 45) 47) u175 175),Z3614⟩,⟨⟨Z726,(R Z5135 u14 14),Z726,Z726⟩,⟨(R u94 Z1534 94),(R Z7375 u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u116 Z2687 116),Z4096⟩,⟨⟨Z911,(R Z5604 u56 56),Z911,Z911⟩,(R (R (R Z1735 u2 2) u38 38) u162 162),Z2857,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4760 u8 8) u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R Z6317 u104 104),Z1182,Z1182⟩,(R u108 Z2145 108),(R u47 Z3219 47)⟩,⟨⟨(R u65 Z447 65),Z5010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),Z6783,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2499 57),Z3780⟩,⟨⟨Z783,(R (R Z5174 u14 14) u56 56),Z783,Z783⟩,⟨(R u94 Z1550 94),(R Z7465 u104 104),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u37 Z2712 37),(R (R Z4176 u14 14) u56 56)⟩,⟨⟨(R u91 Z964 91),(R Z5749 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,Z1814,(R u121 Z2940 121),Z4536⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4802 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1223 u56 56) u152 152),Z6394,(R (R Z1223 u56 56) u152 152),(R (R Z1223 u56 56) u152 152)⟩,(R u108 Z2256 108),Z3280⟩,⟨⟨(R u91 Z544 91),(R Z5075 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),(R Z6848 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2574,Z3863⟩,⟨⟨Z813,Z5366,Z813,Z813⟩,⟨(R u91 Z1590 91),(R Z7543 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4276⟩,⟨⟨(R Z1013 u52 52),Z5845,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u116 Z1854 116),(R u57 Z2956 57),Z4600⟩⟩,⟨⟨⟨Z188,(R Z4858 u8 8),Z188,Z188⟩,⟨Z1245,Z6562,Z1245,Z1245⟩,(R u108 Z2273 108),Z3538⟩,⟨⟨(R u108 Z610 108),(R Z5105 u14 14),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7129 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u116 Z2626 116),(R Z4016 u8 8)⟩,⟨⟨(R Z852 u21 21),(R Z5460 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1640,(R Z7745 u104 104),Z1640,Z1640⟩,Z2819,Z4360⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5990,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z1901 101),(R u121 (R u91 Z3038 91) 121),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4740 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,Z6158,Z1154,Z1154⟩,(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R u121 Z3143 121)⟩,⟨⟨Z387,(R Z4904 u14 14),Z387,Z387⟩,⟨(R u10 Z1327 10),(R (R Z6626 u104 104) u128 128),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u47 (R u46 Z2439 46) 47),Z3620⟩,⟨⟨(R u47 Z739 47),(R (R Z5144 u14 14) u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u94 Z1538 94),Z7408,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u116 Z2692 116),Z4116⟩,⟨⟨Z929,(R Z5634 u56 56),Z929,Z929⟩,Z1759,(R u116 Z2892 116),Z4476⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4764 u8 8) u14 14) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1187 85),Z6337,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u47 Z2181 47),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u10 Z469 10),Z5040,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1389 91),Z6796,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2547,Z3792⟩,⟨⟨(R (R (R Z798 u8 8) u14 14) u144 144),(R Z5178 u14 14),(R (R (R Z798 u8 8) u14 14) u144 144),(R (R (R Z798 u8 8) u14 14) u144 144)⟩,⟨(R u27 Z1558 27),(R Z7487 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2732 101),Z4192⟩,⟨⟨(R u91 Z980 91),Z5760,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1819,(R u121 Z2944 121),Z4552⟩⟩,⟨⟨⟨Z141,(R (R Z4809 u8 8) u56 56),Z141,Z141⟩,⟨Z1229,Z6460,Z1229,Z1229⟩,(R u108 Z2261 108),Z3341⟩,⟨⟨(R u91 Z557 91),(R Z5083 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z6861 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2581 116),Z3879⟩,⟨⟨Z818,Z5381,Z818,Z818⟩,⟨(R u91 Z1597 91),(R Z7644 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2790,Z4292⟩,⟨⟨(R u116 Z1025 116),Z5850,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2976 121),Z4616⟩⟩,⟨⟨⟨Z192,(R (R Z4879 u8 8) u56 56),Z192,Z192⟩,⟨Z1249,(R Z6570 u104 104),Z1249,Z1249⟩,(R u101 Z2322 101),Z3568⟩,⟨⟨(R (R (R (R Z640 u5 5) u14 14) u45 45) u141 141),(R Z5112 u14 14),(R (R (R (R Z640 u5 5) u14 14) u45 45) u141 141),(R (R (R (R Z640 u5 5) u14 14) u45 45) u141 141)⟩,⟨(R u94 Z1476 94),(R Z7144 u128 128),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u116 Z2674 116),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5472,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1649,(R Z7768 u128 128),Z1649,Z1649⟩,(R (R Z2829 u56 56) u183 183),Z4384⟩,⟨⟨Z1095,Z5996,Z1095,Z1095⟩,Z1958,(R (R Z3073 u44 44) u52 52),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4752 u8 8) u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),Z6246,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R (R Z2086 u45 45) u169 169),(R u46 Z3166 46)⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4910 u14 14),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u27 Z1364 27),Z6704,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u46 Z2449 46),Z3658⟩,⟨⟨Z755,(R Z5150 u14 14),Z755,Z755⟩,⟨(R u94 Z1542 94),Z7431,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u116 Z2696 116),(R Z4132 u14 14)⟩,⟨⟨Z933,Z5715,Z933,Z933⟩,Z1765,(R u57 Z2916 57),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4776 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1194,(R Z6346 u128 128),Z1194,Z1194⟩,(R u108 Z2200 108),Z3265⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R Z5061 u14 14),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1393 91),(R Z6805 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2561,Z3835⟩,⟨⟨Z805,(R (R Z5188 u14 14) u56 56),Z805,Z805⟩,⟨(R u27 Z1565 27),(R Z7504 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2740 101),Z4232⟩,⟨⟨Z992,Z5773,Z992,Z992⟩,(R (R Z1839 u44 44) u52 52),(R u57 Z2948 57),Z4568⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),(R (R Z4834 u8 8) u56 56),(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨Z1234,Z6486,Z1234,Z1234⟩,(R u108 Z2265 108),Z3437⟩,⟨⟨(R u10 Z567 10),(R Z5087 u14 14),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1425 91),(R Z7060 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2585,(R (R Z3980 u8 8) u14 14)⟩,⟨⟨Z822,Z5401,Z822,Z822⟩,⟨Z1616,Z7657,Z1616,Z1616⟩,Z2800,Z4312⟩,⟨⟨(R u116 Z1030 116),(R Z5870 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1890 101),(R u121 Z2980 121),(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4886 u8 8),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1254,Z6592,Z1254,Z1254⟩,(R (R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46) u174 174),Z3575⟩,⟨⟨(R Z665 u69 69),(R Z5121 u14 14),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1493 85),(R Z7171 u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2678 116),(R Z4048 u8 8)⟩,⟨⟨Z892,Z5507,Z892,Z892⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7795 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2837,Z4404⟩,⟨⟨(R u6 Z1114 6),(R Z6000 u104 104),(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R u37 Z1962 37),(R u116 (R u108 Z3092 108) 116),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u8 8) u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1177 85),Z6302,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2117,(R u94 Z3193 94)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4918 u14 14),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1380 91),(R Z6740 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3722⟩,⟨⟨Z771,(R Z5156 u14 14),Z771,Z771⟩,⟨(R u94 Z1546 94),(R Z7452 u128 128),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2700,(R Z4156 u14 14)⟩,⟨⟨(R u27 Z941 27),Z5736,(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z1788 u163 163),(R u121 Z2933 121),Z4520⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4784 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z6366,Z1203,Z1203⟩,(R u108 Z2252 108),Z3271⟩,⟨⟨(R u27 Z520 27),(R Z5068 u14 14),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1397 27),Z6826,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2568 116),Z3858⟩,⟨⟨Z809,(R Z5192 u14 14),Z809,Z809⟩,⟨(R u91 Z1580 91),(R Z7530 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2753,Z4252⟩,⟨⟨Z1003,Z5788,Z1003,Z1003⟩,(R u116 Z1847 116),(R u57 Z2952 57),Z4584⟩⟩,⟨⟨⟨Z178,(R Z4852 u8 8),Z178,Z178⟩,⟨Z1241,(R Z6538 u104 104),Z1241,Z1241⟩,(R u108 Z2269 108),Z3508⟩,⟨⟨(R u108 Z598 108),(R Z5100 u14 14),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1429 91),Z7079,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2616 u52 52),(R Z3996 u8 8)⟩,⟨⟨Z826,Z5416,Z826,Z826⟩,⟨(R Z1628 u30 30),(R Z7665 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2804,Z4336⟩,⟨⟨(R u116 Z1035 116),Z5958,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z1895 101),(R u57 (R u27 Z3012 27) 57),Z4652⟩⟩,⟨⟨⟨Z336,(R Z4893 u8 8),Z336,Z336⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6617 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u47 Z2392 47),Z3589⟩,⟨⟨(R Z670 u69 69),(R Z5128 u14 14),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1530 94),(R Z7354 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u116 Z2682 116),Z4068⟩,⟨⟨Z901,Z5550,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7817 u104 104) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2853,Z4432⟩,⟨⟨(R u94 (R u85 Z1126 85) 94),Z6110,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,(R u47 (R u37 Z1972 37) 47),(R u57 Z3110 57),(R Z4716 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4733 u8 8) u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1136 94),(R Z6138 u104 104),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨⟨(R Z352 u69 69),(R Z4901 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,(R Z6622 u104 104),Z1307,Z1307⟩,Z2435,Z3615⟩,⟨⟨(R u47 Z728 47),(R Z5136 u14 14),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u94 Z1535 94),(R (R Z7376 u104 104) u128 128),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u116 Z2688 116),Z4100⟩,⟨⟨Z920,Z5606,Z920,Z920⟩,(R (R (R Z1737 u2 2) u38 38) u162 162),Z2858,Z4460⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4761 u8 8) u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,(R Z6318 u104 104),Z1183,Z1183⟩,(R u108 Z2157 108),Z3220⟩,⟨⟨(R u65 Z450 65),Z5011,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),(R Z6785 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2516 121),Z3784⟩,⟨⟨Z784,(R Z5175 u14 14),Z784,Z784⟩,⟨(R u94 Z1551 94),(R Z7466 u104 104),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u37 Z2714 37),(R Z4180 u14 14)⟩,⟨⟨(R u91 Z967 91),Z5750,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1815,(R u121 Z2941 121),(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4804 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z6454,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,(R u108 Z2258 108),Z3283⟩,⟨⟨(R u91 Z546 91),(R Z5076 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),Z6854,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2578 116),Z3864⟩,⟨⟨Z814,(R Z5369 u56 56),Z814,Z814⟩,⟨(R u91 Z1591 91),(R Z7544 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4280⟩,⟨⟨(R Z1014 u52 52),(R Z5847 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2973 121),Z4604⟩⟩,⟨⟨⟨Z189,(R (R Z4864 u8 8) u56 56),Z189,Z189⟩,⟨Z1246,Z6564,Z1246,Z1246⟩,(R u108 Z2274 108),Z3539⟩,⟨⟨(R u108 Z611 108),(R Z5109 u14 14),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1470 u30 30),(R Z7136 u128 128),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2627 116),(R Z4024 u8 8)⟩,⟨⟨(R u65 Z859 65),Z5461,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1643 94),(R Z7746 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2821,Z4364⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5992,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 (R u91 Z3040 91) 121),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4744 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,Z6162,Z1156,Z1156⟩,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R u121 Z3144 121)⟩,⟨⟨Z396,(R Z4907 u14 14),Z396,Z396⟩,⟨(R Z1329 u30 30),(R (R Z6627 u104 104) u128 128),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u47 Z2443 47),Z3652⟩,⟨⟨(R u47 Z742 47),(R Z5145 u14 14),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 Z1539 94),Z7424,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u116 Z2693 116),Z4120⟩,⟨⟨Z930,(R Z5689 u56 56),Z930,Z930⟩,Z1760,(R u116 Z2898 116),Z4480⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4765 u8 8) u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1188 85),Z6338,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u47 Z2188 47),(R Z3259 u128 128)⟩,⟨⟨(R u10 Z475 10),Z5041,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1390 91),Z6797,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2551,Z3805⟩,⟨⟨(R (R (R Z799 u8 8) u14 14) u144 144),(R Z5181 u14 14),(R (R (R Z799 u8 8) u14 14) u144 144),(R (R (R Z799 u8 8) u14 14) u144 144)⟩,⟨(R u27 Z1559 27),(R Z7488 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2734 101),Z4220⟩,⟨⟨Z985,Z5767,Z985,Z985⟩,Z1822,(R u121 Z2945 121),Z4556⟩⟩,⟨⟨⟨Z161,(R Z4812 u8 8),Z161,Z161⟩,⟨Z1230,(R Z6462 u104 104),Z1230,Z1230⟩,(R u108 Z2262 108),Z3432⟩,⟨⟨(R u91 Z558 91),(R (R Z5084 u14 14) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R (R Z6862 u104 104) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2582 116),Z3881⟩,⟨⟨Z819,Z5383,Z819,Z819⟩,⟨(R u91 Z1598 91),Z7649,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2792,(R Z4300 u56 56)⟩,⟨⟨Z1027,Z5851,Z1027,Z1027⟩,(R u37 Z1880 37),(R u121 Z2977 121),Z4620⟩⟩,⟨⟨⟨Z193,(R Z4882 u8 8),Z193,Z193⟩,⟨Z1250,(R Z6571 u104 104),Z1250,Z1250⟩,(R u46 Z2341 46),Z3570⟩,⟨⟨(R (R (R (R Z642 u5 5) u14 14) u45 45) u141 141),(R Z5113 u14 14),(R (R (R (R Z642 u5 5) u14 14) u45 45) u141 141),(R (R (R (R Z642 u5 5) u14 14) u45 45) u141 141)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z7149 u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u116 Z2675 116),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5490 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1657 u128 128),(R Z7773 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2830 u56 56) u183 183),Z4388⟩,⟨⟨(R u6 Z1107 6),(R Z5997 u104 104),(R u6 Z1107 6),(R u6 Z1107 6)⟩,(R u37 Z1959 37),(R Z3074 u52 52),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4753 u8 8) u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1173,(R Z6262 u104 104),Z1173,Z1173⟩,(R u121 Z2093 121),(R u46 Z3170 46)⟩,⟨⟨(R Z404 u104 104),(R Z4914 u14 14),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1377 27),(R Z6706 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 Z2450 46),Z3660⟩,⟨⟨Z758,(R Z5152 u14 14),Z758,Z758⟩,⟨(R u94 Z1543 94),Z7432,(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u116 Z2697 116),(R Z4140 u14 14)⟩,⟨⟨Z934,Z5716,Z934,Z934⟩,Z1773,(R u57 Z2929 57),Z4504⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4777 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z6354,Z1199,Z1199⟩,(R u108 Z2205 108),Z3267⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R Z5062 u14 14),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138)⟩,⟨Z1394,Z6819,Z1394,Z1394⟩,(R Z2562 u52 52),Z3837⟩,⟨⟨Z806,(R (R Z5189 u14 14) u56 56),Z806,Z806⟩,⟨(R u27 Z1566 27),Z7522,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2742 85) 101),(R Z4240 u56 56)⟩,⟨⟨Z995,Z5778,Z995,Z995⟩,(R (R Z1843 u44 44) u52 52),(R u57 Z2949 57),Z4572⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),(R Z4837 u8 8),(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1235,(R Z6490 u128 128),Z1235,Z1235⟩,(R u108 Z2266 108),Z3439⟩,⟨⟨(R u10 Z576 10),(R Z5090 u14 14),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1426 91),Z7072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2586,(R Z3984 u8 8)⟩,⟨⟨Z823,Z5402,Z823,Z823⟩,⟨Z1625,Z7658,Z1625,Z1625⟩,Z2801,Z4320⟩,⟨⟨(R u116 Z1031 116),(R Z5871 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1891 101),(R u121 Z2981 121),Z4640⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4887 u8 8),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6594,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),Z3577⟩,⟨⟨(R Z666 u69 69),(R Z5122 u14 14),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1527 94),(R Z7299 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u116 Z2679 116),(R Z4052 u14 14)⟩,⟨⟨Z894,Z5508,Z894,Z894⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7796 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2839,(R Z4408 u56 56)⟩,⟨⟨(R u85 Z1122 85),Z6018,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u47 (R u37 Z1969 37) 47),(R u116 (R u108 Z3098 108) 116),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4757 u8 8) u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1178 85),Z6310,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u46 (R u10 Z2124 10) 46),(R u94 Z3202 94)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4919 u14 14),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1381 91),Z6746,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2490 57),Z3763⟩,⟨⟨(R Z773 u111 111),(R Z5163 u14 14),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u94 Z1547 94),(R Z7453 u104 104),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u37 Z2703 37),(R Z4164 u14 14)⟩,⟨⟨(R u27 Z945 27),Z5737,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z1791 u163 163),(R u121 Z2934 121),Z4524⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4788 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,(R Z6370 u104 104),Z1206,Z1206⟩,(R u108 Z2253 108),Z3274⟩,⟨⟨(R u27 Z522 27),(R Z5072 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z6827,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2570 116),Z3859⟩,⟨⟨Z810,Z5276,Z810,Z810⟩,⟨(R u91 Z1584 91),(R Z7531 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2758,Z4256⟩,⟨⟨Z1006,Z5821,Z1006,Z1006⟩,Z1848,(R u57 Z2953 57),Z4588⟩⟩,⟨⟨⟨Z179,(R (R Z4855 u8 8) u56 56),Z179,Z179⟩,⟨Z1242,(R Z6539 u104 104),Z1242,Z1242⟩,(R u108 Z2270 108),Z3509⟩,⟨⟨(R u108 Z600 108),(R Z5101 u14 14),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1430 91),(R Z7087 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2618 u52 52),(R Z4000 u8 8)⟩,⟨⟨Z828,Z5417,Z828,Z828⟩,⟨(R Z1629 u30 30),(R (R Z7666 u104 104) u128 128),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2805,Z4344⟩,⟨⟨Z1036,Z5970,Z1036,Z1036⟩,(R u101 Z1896 101),(R u57 (R u27 Z3014 27) 57),Z4656⟩⟩,⟨⟨⟨(R Z347 u69 69),(R (R Z4894 u8 8) u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6618 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u47 Z2401 47),Z3591⟩,⟨⟨(R u94 Z700 94),(R Z5131 u14 14),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1531 94),(R Z7362 u104 104),(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u116 Z2684 116),Z4080⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z5569,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,Z1712,Z2854,Z4436⟩,⟨⟨(R u85 Z1128 85),Z6114,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u47 (R u37 Z1973 37) 47),(R u57 Z3112 57),(R Z4720 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21090 ok21090)
