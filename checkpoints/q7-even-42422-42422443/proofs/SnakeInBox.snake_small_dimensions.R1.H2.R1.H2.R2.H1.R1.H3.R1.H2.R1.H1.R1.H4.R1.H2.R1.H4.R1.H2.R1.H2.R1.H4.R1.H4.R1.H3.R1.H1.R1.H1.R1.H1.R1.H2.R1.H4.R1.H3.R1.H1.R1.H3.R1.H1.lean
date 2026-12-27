import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s35161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 8191291195521168441358) (lf 57349)) (node (lf 6912532515) (lf 1144021520621748288) (lf 6912532515) (lf 6912532515)) (node (lf 8634058124478226382986) (lf 6862972514117985091624) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 135805658841156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342520455) (lf 3416479) (lf 990873290472652820) (lf 11342520455)) (node (lf 1071961176664227982) (lf 864774695634042904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 1080966176827719726) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 8190993954647226564616) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 139647305891868) (lf 8781713118765142343716) (lf 5838675991)) (node (lf 12416622745) (lf 1026907583170199580) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 1080987070099095636) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527069) (lf 999873892657643528) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52231030431759) (lf 138551552737404) (lf 8707854103567829532742) (lf 52231030431759)) (node (lf 12953575583) (lf 1135024762163740700) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 990868890009886732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162395) (lf 8191291194421656813580) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3277149) (lf 6936669407425293664276) (lf 1204359)) (node (lf 57727112224777) (lf 1117010368419266646) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 9298113868637915480104) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735787) (lf 990906279244038224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43433863667727) (lf 878294296514854936) (lf 7674737332057157451802) (lf 43433863667727)) (node (lf 33538661720085) (lf 8486213926217247342616) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 7822257255745224917044) (lf 6107586587) (lf 6107586587)) (node (lf 1040503) (lf 8117261021547782684680) (lf 1040503) (lf 1040503))) (node (node (lf 10330428896601853558792) (lf 1026907585788018718) (lf 129754989428796) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 98967589650460) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585320401457348688) (lf 9372063005305799114848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443678942) (lf 7305577262904345001996) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12953313433) (lf 1116988374428614702) (lf 8707854109065387671632) (lf 12953313433)) (node (lf 1597507) (lf 138554572242972) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 1071955127135223822) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375401) (lf 8781650055176219508748) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 8117414150532183326740) (lf 4630618117)) (node (lf 7181033507) (lf 1035953271707844708) (lf 7181033507) (lf 7181033507)) (node (lf 15101206733) (lf 1116988376643207214) (lf 15101206733) (lf 15101206733)) (node (lf 132507124990160) (lf 15838666860) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114358739894408) (lf 1135014318682636312) (lf 10335813658) (lf 114358739894408)) (node (lf 9002839869819446395028) (lf 1080962876816392216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 9298167918430513791028) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 936823494653018120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738724379) (lf 954870334661230632) (lf 1071971067906097220) (lf 50031738724379)) (node (lf 68723839311901) (lf 1116988373152940060) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162520133) (lf 806234502379896840) (lf 59930162520133) (lf 59930162520133)) (node (lf 14167680482238421270592) (lf 693631317019148300) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1351717) (lf 1035935128759353396) (lf 130856782774366) (lf 1351717)) (node (lf 1035945575395639430) (lf 7895990176750040891422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 891802890870874148) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424565) (lf 8559982882616152113166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8117504222524730900500) (lf 2617368583)) (node (lf 385063) (lf 138554572365948) (lf 385063) (lf 385063)) (node (lf 64327135043605) (lf 131956429127776) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023635) (lf 130853897240686) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 105562444922908) (lf 108862657576996) (lf 46732801187861)) (node (lf 1368215) (lf 9150593950447406153752) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 9150611983537613340730) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8191291192222633558024) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 107214867365946) (lf 130850474541124) (lf 33537051025421)) (node (lf 9298023808194401697964) (lf 1035930175722176540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705812644005) (lf 98415418540040) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 9395798028) (lf 3260685) (lf 3260685))) (node (node (lf 125905424130181) (lf 1135014320964337722) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 8265105202209998159902) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 12617441340) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 8781496933888400261134) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3178833) (lf 120955809267726) (lf 286727)) (node (lf 11745435815) (lf 1026937272601968724) (lf 11745435815) (lf 11745435815)) (node (lf 14832738445) (lf 8486285992607378423848) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 13288128563) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171595) (lf 3359103) (lf 90170288537626) (lf 1171595)) (node (lf 20401471528) (lf 1026904284635299864) (lf 20401471528) (lf 20401471528)) (node (lf 122609976533143) (lf 1080980470479093806) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 666607516205088776) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 107213927727134) (lf 990895278289092668) (lf 14429659287)) (node (lf 16711688377) (lf 1134993975837704220) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 9298276022413756923988) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139548161054703836) (lf 639588117464072204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10671579287) (lf 837765197531136046) (lf 8781650087062056714310) (lf 10671579287)) (node (lf 17114325179) (lf 131956428505116) (lf 17114325179) (lf 17114325179)) (node (lf 127008828350631) (lf 1071955127001006092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375389) (lf 936825696897597452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3318163) (lf 84672327663636) (lf 1335435)) (node (lf 128104447402149) (lf 1026943873429831776) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730831) (lf 8486529186987256873000) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735727) (lf 1044949474772582480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1216014783430770703) (lf 878300893584719896) (lf 891797397205205018) (lf 1216014783430770703)) (node (lf 93091568025196665124454420) (lf 6862945483724127797272) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16846135515) (lf 1080966177230372916) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 7305649318299359805448) (lf 2089207) (lf 2089207))) (node (node (lf 84122774184073) (lf 1116979578335592478) (lf 936857579513495620) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 123156845821980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321437) (lf 1117024664285020260) (lf 15101321437) (lf 15101321437)) (node (lf 9408965512754617893054) (lf 8559955859918876213260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075615) (lf 1144009972192886830) (lf 8781650092559614853200) (lf 15101075615)) (node (lf 1728707) (lf 1144052852273938460) (lf 1728707) (lf 1728707)) (node (lf 7047258153) (lf 98416223354900) (lf 7047258153) (lf 7047258153)) (node (lf 3195179) (lf 1071933685718958092) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9932668948) (lf 9463472261)) (node (lf 163834346553390) (lf 1117018065000661092) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 131953476337716) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 16577839214) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 107212987154460) (lf 8707908122574102265882) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 8264979098121896673304) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1144046258828066868) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615707) (lf 1044909887320522760) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404369013426501156891) (lf 1026927928699289640) (lf 15570108484) (lf 10404369013426501156891)) (node (lf 11658900736126696767516) (lf 954862082686615580) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 64328745918533) (lf 891787497708085256) (lf 64328745918533) (lf 64328745918533)) (node (lf 3252619) (lf 90169349013516) (lf 3252619) (lf 3252619))) (node (node (lf 10773348927598900822020) (lf 1135014320561684532) (lf 15570305128) (lf 10773348927598900822020)) (node (lf 4765294601) (lf 8264952079822667284510) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 936847139790258212) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 738668408778031118) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8781587009179482718228) (lf 11208302727)) (node (lf 3154436111) (lf 1135043454868357240) (lf 3154436111) (lf 3154436111)) (node (lf 134705007206549) (lf 1117019162968784998) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056371) (lf 7305541231908302716936) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190675) (lf 123154631229468) (lf 8117504231320823922724) (lf 99516071190675)) (node (lf 4362543157) (lf 9298185917435860516888) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 9298276008120105762874) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 120955406614536) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51129237020685) (lf 117659288035414) (lf 8560226107782356140102) (lf 51129237020685)) (node (lf 1135012671898681516) (lf 1144016568389681180) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1062977070778040484) (lf 76970377764876) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211535) (lf 1071933684510654476) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436549) (lf 1008911878976176192) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 8486511167091189219358) (lf 1794253) (lf 1794253)) (node (lf 200119438647396) (lf 114354578554931) (lf 200119438647396) (lf 200119438647396)) (node (lf 3408193) (lf 990869989521653774) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 130851414065166) (lf 548899)) (node (lf 15503581351) (lf 131955624009812) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 9150395800859894513704) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 1044943977214443590) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 17985282052) (lf 3342721) (lf 8117414153830718210074) (lf 17985282052)) (node (lf 483379) (lf 1134990677302804504) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 9298167915131978907694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 8117233999950018412552) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 878300893987373086) (lf 108864268189756) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 837761893560287260) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 9150612004428334268512) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1139544861982818492) (lf 8117206980551277395980) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10671546511) (lf 954870335063883822) (lf 1071965571556163654) (lf 10671546511)) (node (lf 9371810785588751483038) (lf 1035953265466703900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076843046387410583718) (lf 98415820701710) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597603) (lf 3490145) (lf 693635715065659412) (lf 1597603)) (node (lf 128104447385737) (lf 131956429316192) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165199) (lf 1080990365681238056) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762365821102) (lf 114361222824016) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1171597) (lf 1008889888743620632) (lf 8707800036183045177370) (lf 1171597)) (node (lf 134702591025317) (lf 6862972505321892069400) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070875) (lf 8265006135112823734324) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259515496) (lf 8191093033839028895752) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715094446217) (lf 1144001176099864606) (lf 1044943972181000260) (lf 101715094446217)) (node (lf 35738222026805) (lf 138550008840220) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 1144046262183510118) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808609) (lf 7305604284502109274124) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1843393) (lf 864790093830291508) (lf 1071971069114302544) (lf 1843393)) (node (lf 1630279) (lf 8412471989217083588638) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 990873289868673044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178801) (lf 7305577264003856629774) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3260781) (lf 1071938082557165588) (lf 11074117765)) (node (lf 130303739076749) (lf 1144039662764933220) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 131953878990906) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1044957171353976926) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 13087637532) (lf 891802890871013412) (lf 14161240211)) (node (lf 1515671) (lf 9297996766251510611992) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 8412670162993851039802) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266875) (lf 108860778528776) (lf 8255266875) (lf 8255266875))) (node (node (lf 837756402512576650) (lf 1116999921246863400) (lf 999920069864292420) (lf 837756402512576650)) (node (lf 103916399665325) (lf 1035926877187244060) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598382910851810972958756) (lf 12013600776) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3547567) (lf 846753700323491852) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130211) (lf 954870335869190202) (lf 8560289170271767347292) (lf 125905424130211)) (node (lf 7047094341) (lf 9297969747952281223198) (lf 7047094341) (lf 7047094341)) (node (lf 909419) (lf 990882084149420068) (lf 909419) (lf 909419)) (node (lf 3506487) (lf 8117306060842591354894) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 127553281785876) (lf 13355835527)) (node (lf 7449468943) (lf 1144052853146370172) (lf 7449468943) (lf 7449468943)) (node (lf 134154714497172) (lf 1135043457082949752) (lf 134154714497172) (lf 134154714497172)) (node (lf 9224480056518695862450) (lf 8190984947447971807240) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954846693886673028) (lf 126453166161948) (lf 8781587017975575740452) (lf 954846693886673028)) (node (lf 4362543145) (lf 756691601501437980) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 9298167925027583557696) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889361469) (lf 130851011411976) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10478164998020038606868) (lf 125357413204068) (lf 120959567364166) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 131954280759324) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 891789696731340812) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 8117459182130410602508) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 1035935129564659776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 9371954882630858309662) (lf 1794255) (lf 1794255)) (node (lf 139104127639725) (lf 557107) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 108861181181966) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 8707854072781503954958) (lf 1204357)) (node (lf 2751782949) (lf 1144030866671910996) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 9150422822457658785832) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182190) (lf 13959299123) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13758734477) (lf 107212584484888) (lf 10335322138) (lf 13758734477)) (node (lf 1532083) (lf 6862900447727854010392) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 9150620984139798331438) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 693629113969360904) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759285257) (lf 954870333990141982) (lf 114361826410556) (lf 31337759285257)) (node (lf 8254873627) (lf 1035920280117379100) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 1117024664016584800) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457101795695841518534718) (lf 639588121490604044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966841503) (lf 1026916381881040942) (lf 129756331606096) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 131956831207452) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755045) (lf 9529876494) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195173) (lf 8560280119092047478796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 90169885884436) (lf 2483101701)) (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125265038) (lf 954858790057574446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 15570722920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1155209) (lf 131951597019160) (lf 122056126218266) (lf 1155209)) (node (lf 134702322458773) (lf 7896017195049270280216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 9298122882434240004148) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 103363220307976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 17044376608787) (lf 878297596123529256) (lf 990906273405468740) (lf 17044376608787)) (node (lf 68723570860085) (lf 963865983540641820) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 1144052859924365436) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590849) (lf 8191048000041778364428) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 319523) (lf 1008905281906409524) (lf 130856648556636) (lf 319523)) (node (lf 127008023044231) (lf 9297915704756752678942) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 936847139119169562) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309873) (lf 7305604285601620901902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 3211631) (lf 8560181044298291658772) (lf 1543577607)) (node (lf 129753983254668) (lf 1135033563021803622) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 1135012670757371968) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 127555362357352) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 98965375057948) (lf 999889283538518052) (lf 29139004497941)) (node (lf 1466519) (lf 9298122867041077215256) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520916) (lf 9150593969139103825978) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8781541966586139164680) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618172539877081226) (lf 107214062059566) (lf 1044957166320730180) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 864793387331960860) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425509) (lf 1112516660436992008) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227913) (lf 8560136003903971360780) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 131954483085370) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 9150422816960100646942) (lf 745551) (lf 745551)) (node (lf 15906726115) (lf 103366106054716) (lf 15906726115) (lf 15906726115)) (node (lf 3440955) (lf 846754799835119630) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3187075) (lf 8191345242015231868948) (lf 1122313)) (node (lf 130854635823270) (lf 94568200765464) (lf 130854635823270) (lf 130854635823270)) (node (lf 52232641470535) (lf 8486313017503677579310) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131093) (lf 6936615357632695353352) (lf 8121131093) (lf 8121131093))) (node (node (lf 954862087250813060) (lf 136348770959388) (lf 130852890460196) (lf 954862087250813060)) (node (lf 8120639529) (lf 837756396002066460) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 1135039060378615872) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852565098911132447113276) (lf 8707854069482969071624) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 17044242358287) (lf 16107724972) (lf 130855172161606) (lf 17044242358287)) (node (lf 4228243487) (lf 1117009263874179100) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118569510) (lf 1112503466565697548) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408153) (lf 8781541968785162420236) (lf 3408153) (lf 3408153))) (node (node (lf 2751782947) (lf 1116999922857476160) (lf 2751782947) (lf 2751782947)) (node (lf 1925315) (lf 9298194927933650157598) (lf 1925315) (lf 1925315)) (node (lf 139104396091597) (lf 120958292295748) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260741) (lf 8781541969884674048014) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 8707800029585975410702) (lf 286725)) (node (lf 6912598055) (lf 963886881576763476) (lf 6912598055) (lf 6912598055)) (node (lf 14832771277) (lf 7084333443002902364200) (lf 14832771277) (lf 14832771277)) (node (lf 130307497500845) (lf 12013535300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11342651529) (lf 3441021) (lf 738675005847797786) (lf 11342651529)) (node (lf 4362461225) (lf 954846689523630104) (lf 4362461225) (lf 4362461225)) (node (lf 122609976631495) (lf 9150422825756193669166) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 8559928836122088685576) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838725143) (lf 139651063988252) (lf 1071946879858491428) (lf 5838725143)) (node (lf 16711622837) (lf 1035914782559158300) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 9150593983432754987092) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 1044909888931430408) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551816850382935736334) (lf 139649520590974) (lf 8781641079862801956934) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 1144031961552699420) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 1044933529236733964) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195163) (lf 8560226075896518934540) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3293533) (lf 693635711039127572) (lf 1335431)) (node (lf 7046766601) (lf 1135024766928781398) (lf 7046766601) (lf 7046766601)) (node (lf 7449731087) (lf 8486511172588747358248) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735783) (lf 990906275217506384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215997190170861574) (lf 94568201674776) (lf 108861986488346) (lf 1215997190170861574)) (node (lf 93091568025198314593337380) (lf 9150296712871999160344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255135771) (lf 8264979113515059462196) (lf 8255135771) (lf 8255135771)) (node (lf 974951) (lf 8191047997842755108872) (lf 974951) (lf 974951))) (node (node (lf 1261038683667218440) (lf 1026927928028200990) (lf 130854501072956) (lf 1261038683667218440)) (node (lf 138001528610971) (lf 102266124582940) (lf 138001528610971) (lf 138001528610971)) (node (lf 1585337444088922204) (lf 9372081019704308629600) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1148555360443678910) (lf 7674512144379207122956) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100797081) (lf 1116999921649516590) (lf 8781641085360360095824) (lf 15100797081)) (node (lf 565315) (lf 139654083887132) (lf 565315) (lf 565315)) (node (lf 7047274537) (lf 98415821193230) (lf 7047274537) (lf 7047274537)) (node (lf 3457321) (lf 999876091680899084) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 8560136008302017871892) (lf 2483200005)) (node (lf 7181131823) (lf 131956697292900) (lf 7181131823) (lf 7181131823)) (node (lf 16174948557) (lf 1144009974407479342) (lf 16174948557) (lf 16174948557)) (node (lf 132507124957392) (lf 16577822828) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1812111379) (lf 1144021517937393688) (lf 8191345245313766752282) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 9297969744653746339864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718556701) (lf 1080989266974900276) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905708339384) (lf 9127362568) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 32437673615379) (lf 963877533915988008) (lf 114357799878724) (lf 32437673615379)) (node (lf 68723570810909) (lf 1135002771930857500) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430971973) (lf 74771354509320) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162371) (lf 738667309266403340) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 131953476067380) (lf 14899216478) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 8264925058224903012382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 891811143516471332) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473717) (lf 8707556835206096961550) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764852231) (lf 3359091) (lf 8191291198819703324692) (lf 4764852231)) (node (lf 516143) (lf 138554572824700) (lf 516143) (lf 516143)) (node (lf 12544308438262509879364) (lf 1117015864433901664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 107215269134364) (lf 8707755005684329529380) (lf 83417800140907063963435012)) (node (lf 2023591) (lf 9298167903037351002136) (lf 2023591) (lf 2023591)) (node (lf 69825498701915) (lf 9150620990736868098106) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 8560226073697495678984) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 105564660129856) (lf 114362497499206) (lf 51129237069837)) (node (lf 1135012671898730676) (lf 131953878056988) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 134706081079461) (lf 74775381598216) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293453) (lf 990868890010025996) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 1144021520219095098) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486246157188972610) (lf 9150548917749667250206) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 200118431989860) (lf 1071960077420576828) (lf 200118431989860) (lf 200118431989860)) (node (lf 3309885) (lf 891790796243107854) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 122055320911886) (lf 548871)) (node (lf 15503532199) (lf 1026937276360065108) (lf 15503532199) (lf 15503532199)) (node (lf 15906480269) (lf 9150368779262130241576) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 13289021510) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 3383707) (lf 846761396904886298) (lf 1269899)) (node (lf 20401618990) (lf 1035911484024258584) (lf 20401618990) (lf 20401618990)) (node (lf 1108007568553951430) (lf 8486511175887282241582) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 7305577260705321746440) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 783713205909569566) (lf 1044938474622844988) (lf 10671546515)) (node (lf 12416524441) (lf 1144001175226662940) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 1080987070233313366) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1139548161054703804) (lf 7305550241306580729868) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671579279) (lf 878304193596047406) (lf 8707908146763358076998) (lf 10671579279)) (node (lf 12819226783) (lf 1117015860944044060) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 98415686975500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391773) (lf 120955675049996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3342687) (lf 8117261028144852451348) (lf 1597579)) (node (lf 128104447402121) (lf 1035951072684589152) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448463) (lf 1080989266169593896) (lf 14027448463) (lf 14027448463)) (node (lf 140203773452463) (lf 1062963873282097232) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 878304192119652376) (lf 114359544709146) (lf 11745353871)) (node (lf 103916265447589) (lf 8264898033328603856920) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 9150422829054728552500) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 7674584199774221926408) (lf 2023655) (lf 2023655))) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 13288128580) (lf 10268893321)) (node (lf 1126003273486450842) (lf 125355869110300) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321425) (lf 1135039062794535012) (lf 15101321425) (lf 15101321425)) (node (lf 70927023841401) (lf 666609719254876172) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1581209) (lf 1144021519413788718) (lf 8707908152260916215888) (lf 1581209)) (node (lf 1859779) (lf 6641584558137745408030) (lf 1859779) (lf 1859779)) (node (lf 8121032745) (lf 135799618699284) (lf 8121032745) (lf 8121032745)) (node (lf 3244331) (lf 5682263785514463297550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 990873288056537108) (lf 10000343173)) (node (lf 163834346553378) (lf 1135032459752079460) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430150867) (lf 1135006073687605300) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 1048695) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 92368305192988) (lf 846766894463025188) (lf 14161191059)) (node (lf 1515699) (lf 8412553050711841521688) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 9298276004821570879540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615675) (lf 1071931485487398920) (lf 8389615675) (lf 8389615675))) (node (node (lf 10404369013426366930962) (lf 1035920282600914984) (lf 15838576708) (lf 10404369013426366930962)) (node (lf 106115557187765) (lf 963869282075574300) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162274341) (lf 891787500996575240) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260675) (lf 8117306059743079727116) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927599102173188) (lf 1144021519816441908) (lf 130857722298476) (lf 10773348927599102173188)) (node (lf 7047094343) (lf 8412526032412612132894) (lf 7047094343) (lf 7047094343)) (node (lf 7449976939) (lf 936838890433151012) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 7305649321597894688782) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 936830094944108564) (lf 13355786375)) (node (lf 7449468967) (lf 1135043458626453624) (lf 7449468967) (lf 7449468967)) (node (lf 134155184283858) (lf 136355549380728) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859795) (lf 7674476113383164837896) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 123158389325852) (lf 8191291207615796346916) (lf 117110136283283)) (node (lf 3825639465) (lf 9150620972045170425880) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 1080980471687053376) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889558109) (lf 122054918258696) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569877) (lf 123156846174304) (lf 8707800060372300988486) (lf 51131384569877)) (node (lf 4362592315) (lf 954868679756480540) (lf 4362592315) (lf 4362592315)) (node (lf 1099005867797004452) (lf 98415686483980) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244303) (lf 76974404435980) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 1008913531800387648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 1080987066475216926) (lf 1925325) (lf 1925325)) (node (lf 139104396091627) (lf 114361222430788) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 999877188910612494) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9530507278) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 1117009268907638868) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 8264979106917989695528) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1112516664597741638) (lf 1957999) (lf 1957999))) (node (node (lf 17985404941) (lf 9328680988) (lf 8560136011600552755226) (lf 17985404941)) (node (lf 417827) (lf 6198817661073102192664) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 9371954891426951331886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 8559955857719852957704) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 837756401438113822) (lf 8117459208518689669180) (lf 14429642887)) (node (lf 1531963) (lf 954855485616750620) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 9298185957018279116896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 8190993956846249820172) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 963865987097739310) (lf 120960238452816) (lf 14966579351)) (node (lf 1581121) (lf 131956696973340) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 891811142040076302) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 130851279847436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 738671707312914452) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1117015862219309152) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040845519) (lf 9150620980841263448104) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 14764703795) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026924173) (lf 1008913529116033048) (lf 8781587012478017601562) (lf 14026924173)) (node (lf 103915996881045) (lf 9297942723055982067736) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569883) (lf 1080969475765305396) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 8781388844198808289288) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393353) (lf 1144021518340046878) (lf 1071965570347876420) (lf 12416393353)) (node (lf 35738222026781) (lf 810743593928343580) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181492323) (lf 9298276032309361573990) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808577) (lf 7674539165976971395084) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123158188507288) (lf 878307492533633076) (lf 122060555403356) (lf 123158188507288)) (node (lf 6912925767) (lf 8486258965512056012830) (lf 6912925767) (lf 6912925767)) (node (lf 132506789404841) (lf 846761400327438362) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 7674512145478718750734) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 130304812884109) (lf 131956831969382) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 1135009372222488634) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 1071978769118249054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 95666840125468) (lf 936838887815807012) (lf 7748434236364146507923)) (node (lf 2023609) (lf 7822284261949826400280) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 8486457139288823463994) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114833147) (lf 8117459179931387346952) (lf 17114833147) (lf 17114833147))) (node (node (lf 981871590588432522) (lf 1135014319756378152) (lf 1044956066809086020) (lf 981871590588432522)) (node (lf 139100906021045) (lf 131953475354652) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678058756990325784612) (lf 9127780360) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3383707) (lf 7305757406889440149516) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499043) (lf 1008913531397734458) (lf 8781650099156684619868) (lf 99517413499043)) (node (lf 5436383241) (lf 8264979101420431556638) (lf 5436383241) (lf 5436383241)) (node (lf 876643) (lf 1062947929356861476) (lf 876643) (lf 876643)) (node (lf 3522871) (lf 8191093037137563779086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 129752305074196) (lf 13355901063)) (node (lf 131403384938639) (lf 1144052856904466556) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1144050656337707128) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 8559919828922833928200) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 126456924258332) (lf 120957285662756) (lf 954862087250813074)) (node (lf 4362543129) (lf 94568603435036) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 9371954901322555981888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68726792364093) (lf 9127854088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164998020038606860) (lf 126456924831846) (lf 122059079008326) (lf 10478164998020038606860)) (node (lf 4228341807) (lf 1135012667535654940) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 891811141905858572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227925) (lf 8191246158425383026700) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113556504708) (lf 131954281373760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 8486529181489698734110) (lf 1925327) (lf 1925327)) (node (lf 139104396091621) (lf 1466436) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 8117459183229922230286) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 8781650056275731136526) (lf 1335429)) (node (lf 3825541157) (lf 1008923977362178134) (lf 3825541157) (lf 3825541157)) (node (lf 7449731143) (lf 9297996775047603634216) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 13960110160) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828891447050372) (lf 711652313336627224) (lf 1044919782925172762) (lf 918828891447050372)) (node (lf 1466531) (lf 7895918115857467949080) (lf 1466531) (lf 1466531)) (node (lf 6376087635) (lf 9298194936729743179822) (lf 6376087635) (lf 6376087635)) (node (lf 16443416757) (lf 7305604282303086018568) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 963877533244899358) (lf 120958896275516) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 131952669949980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 1135039062526099552) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824415) (lf 5682263784414951669772) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592719) (lf 1026927929101942830) (lf 130855843250256) (lf 122608365592719)) (node (lf 12953575613) (lf 1117019159478976540) (lf 12953575613) (lf 12953575613)) (node (lf 7047274597) (lf 12013649934) (lf 7047274597) (lf 7047274597)) (node (lf 3227941) (lf 8781641047976964751372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 8117306064141126238228) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1135030264486920288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 1026916384095633454) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 15570231400) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026907785) (lf 131954482806808) (lf 127553684439066) (lf 14026907785)) (node (lf 6936804533563976614036) (lf 8264952076524132401176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057755) (lf 8486511179185817124916) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905708437736) (lf 8117414143935113560072) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 999913472794427460) (lf 32437673631771)) (node (lf 68723570860061) (lf 1008901980485435420) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 806221308240166920) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 8559982881516640485388) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 811043) (lf 1008913530995081268) (lf 14764998748) (lf 811043)) (node (lf 1035945575865442498) (lf 963864888861179934) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 1044933530176258074) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326257) (lf 7674539167076483022862) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 8781541973183208931348) (lf 2617319431)) (node (lf 129754989961356) (lf 1144040762276560998) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132995625029) (lf 1144019870012129344) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 1071986465699643500) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 107214463729692) (lf 1071946878650187812) (lf 46731190542357)) (node (lf 1564839) (lf 8412724187497681911832) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520908) (lf 9298167921729048674362) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114816747) (lf 891787501600555016) (lf 17114816747) (lf 17114816747))) (node (node (lf 15944730714125) (lf 98967590363188) (lf 1071978764487606340) (lf 15944730714125)) (node (lf 139101174472877) (lf 954865381221548060) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681061) (lf 1062947927477813256) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178765) (lf 8781496932788888633356) (lf 3178765) (lf 3178765))) (node (node (lf 95119098552453) (lf 1116994971498381370) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 9297996769550045495326) (lf 876623) (lf 876623)) (node (lf 16846266603) (lf 135802303053884) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 7305757407988951777294) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 8560280123490093989908) (lf 22541666164741)) (node (lf 130853629116558) (lf 783709901133414424) (lf 130853629116558) (lf 130853629116558)) (node (lf 47834326425623) (lf 7822257252446690033710) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131061) (lf 639585918440816648) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 136352529055772) (lf 11006902308) (lf 1237015)) (node (lf 8120639513) (lf 954849988058529820) (lf 8120639513) (lf 8120639513)) (node (lf 123710025162911) (lf 1144046259633373248) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 990866693402886152) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636696870927) (lf 136350985707640) (lf 13288603718) (lf 34636696870927)) (node (lf 8523341855) (lf 1008923970718318620) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563297027211302) (lf 9395658764) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424537) (lf 891789700623810572) (lf 3424537) (lf 3424537))) (node (node (lf 3154452519) (lf 1135012668542779456) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 1144046257351671838) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 127555362160708) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 891790800135438350) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 8781587005880947834894) (lf 548869)) (node (lf 6912532487) (lf 1008922874092453972) (lf 6912532487) (lf 6912532487)) (node (lf 15906513101) (lf 8264925063722461151272) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 936857586157355078) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 756688309476966532) (lf 3473789) (lf 7305649328194964455450) (lf 756688309476966532)) (node (lf 167130062766120) (lf 963853888912588824) (lf 167130062766120) (lf 167130062766120)) (node (lf 122609976631447) (lf 1080969475362652206) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 8781289765007005958152) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893331) (lf 878294296917508126) (lf 891816085010546748) (lf 10268893331)) (node (lf 12953526441) (lf 131951998779420) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612319) (lf 9298167936022699835476) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664395965) (lf 1071931486695702536) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551960982613777399830) (lf 139651064365182) (lf 990900778263347270) (lf 10551960982613777399830)) (node (lf 12819325103) (lf 1026943867054456860) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 1112516660705427468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277083) (lf 8707800028486463782924) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3342685) (lf 7305604288900155785236) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 1144031966183538774) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14027448519) (lf 9150593959243499175976) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058031) (lf 999913478498795600) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1216014782356905990) (lf 107213927677976) (lf 8560181047596826542106) (lf 1216014782356905990)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967087323) (lf 8412553066105004310580) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 8707556831907562078216) (lf 974935) (lf 974935))) (node (node (lf 1261038683667202056) (lf 1035935127282958366) (lf 12617515068) (lf 1261038683667202056)) (node (lf 855787295844221082) (lf 105564659515420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585337444088922192) (lf 1080990369707769956) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1148555360443547838) (lf 81373255860236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1581215) (lf 1135002772938129454) (lf 990906275821486160) (lf 1581215)) (node (lf 581699) (lf 1135043453861691420) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 693635714461679636) (lf 8121032805) (lf 8121032805)) (node (lf 3522857) (lf 8781695091172493295628) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 891794094777991188) (lf 4630683653)) (node (lf 163831125229602) (lf 131956697751652) (lf 163831125229602) (lf 163831125229602)) (node (lf 16175079633) (lf 837768498280611892) (lf 16175079633) (lf 16175079633)) (node (lf 132506990739664) (lf 15973376110) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1812127763) (lf 86870746972188) (lf 8560280126788628873242) (lf 1812127763)) (node (lf 466967) (lf 7822257240352062128152) (lf 466967) (lf 466967)) (node (lf 12839492374438441861204) (lf 9150620987438333214772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056315) (lf 990866690986770440) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 1008913530189774888) (lf 14764703812) (lf 50031738740763)) (node (lf 11658630518499585720348) (lf 837768490630152220) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 59930430971941) (lf 98415418048520) (lf 59930430971941) (lf 59930430971941)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 10773132748219717271556) (lf 131954483036212) (lf 129757942218856) (lf 10773132748219717271556)) (node (lf 5436399685) (lf 1080959578684112926) (lf 5436399685) (lf 5436399685)) (node (lf 1117020816129425576) (lf 891802894159364132) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506485) (lf 8781343811501069385742) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3391859) (lf 8560226080294565445652) (lf 9597689991)) (node (lf 385039) (lf 139654083993726) (lf 385039) (lf 385039)) (node (lf 12544308438262509879316) (lf 1144037462198173792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 116557561364508) (lf 8781541981979301953572) (lf 83418980732527781374738436)) (node (lf 9076653869361316282518) (lf 8486529178191163850776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034719) (lf 9298194943326812946490) (lf 53332690034719) (lf 53332690034719)) (node (lf 9372081034554964132026) (lf 8781587002582412951560) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 107215270019136) (lf 8117504250012521594950) (lf 51131384569883)) (node (lf 1135012671898730668) (lf 1116994970222805020) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1099008067021611234) (lf 806222408020246540) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3326221) (lf 999876089398984716) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 954870336271843392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695949) (lf 9298122870339612098590) (lf 1695949) (lf 1695949)) (node (lf 200119438647402) (lf 108863664209988) (lf 200119438647402) (lf 200119438647402)) (node (lf 3350935) (lf 936826793187901454) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 127552879132686) (lf 286739)) (node (lf 15503515811) (lf 1035944475614822484) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472298815628) (lf 6862999535715749363752) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298240007368015970476) (lf 13288529990) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155085) (lf 3441023) (lf 7305757414586021543962) (lf 1155085)) (node (lf 20401618984) (lf 131951596109848) (lf 20401618984) (lf 20401618984)) (node (lf 1108007568553951382) (lf 1080987067548958766) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 7674512142180183867400) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 878297595452440606) (lf 1071960072789721148) (lf 14429642899)) (node (lf 16711622825) (lf 783718697226534940) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 9150621006130030886998) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1139548161054572732) (lf 7674485122781442850828) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12819095707) (lf 864786795295408174) (lf 1044943973791891526) (lf 12819095707)) (node (lf 17114325167) (lf 1135030259721961500) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 806234502782550030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440925) (lf 122055186694156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8559982885914686996500) (lf 1335443)) (node (lf 101716168319113) (lf 131956428857440) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 9150611973642008690728) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 1071971072536854608) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600842271574514024582) (lf 878307490654584856) (lf 8117504225823265783834) (lf 7600842271574514024582)) (node (lf 103916265447573) (lf 8486258962213521129496) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 9297996781644673400884) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 90169080578056) (lf 2023639) (lf 2023639))) (node (node (lf 10268876937) (lf 1134993976845107230) (lf 990900775847247940) (lf 10268876937)) (node (lf 1126004372998078618) (lf 16107536412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305041) (lf 9298276031209849946212) (lf 15101305041) (lf 15101305041)) (node (lf 70927023841377) (lf 6936669403027247153164) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1843353) (lf 837768496066019380) (lf 1044949471350030416) (lf 1843353)) (node (lf 6778691653) (lf 6862945487022662680606) (lf 6778691653) (lf 6778691653)) (node (lf 132506789404901) (lf 936847138716516372) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309867) (lf 6051198666989325418510) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 1044916484390289428) (lf 11074084997)) (node (lf 103915460010125) (lf 1135032463510175844) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 864793394579767354) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 1044956071842349148) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 107213658325020) (lf 7305757420083579682852) (lf 10403111059)) (node (lf 1564857) (lf 8486340027006813945880) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 8265006138411358617658) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523833435) (lf 74775381180424) (lf 8523833435) (lf 8523833435))) (node (node (lf 10404369013426501148690) (lf 1035935127954047016) (lf 15972810820) (lf 10404369013426501148690)) (node (lf 106115557187757) (lf 1008905279020367900) (lf 106115557187757) (lf 106115557187757)) (node (lf 107598678076773038304280644) (lf 936847137911209992) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3318163) (lf 8191093036038052151308) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552483) (lf 864793392365174842) (lf 15838740588) (lf 95119098552483)) (node (lf 5436399625) (lf 8486313008707584557086) (lf 5436399625) (lf 5436399625)) (node (lf 893035) (lf 11006271524) (lf 893035) (lf 893035)) (node (lf 3424567) (lf 7674584203072756809742) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 120956211920916) (lf 10134610055)) (node (lf 7449468943) (lf 1144050654123114616) (lf 7449468943) (lf 7449468943)) (node (lf 120960574963860) (lf 138554572636284) (lf 120960574963860) (lf 120960574963860)) (node (lf 1859763) (lf 76974940848136) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 125353654517788) (lf 8560226089090658467876) (lf 117110136316053)) (node (lf 3825639449) (lf 9298194924635115274264) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451359) (lf 1080987068756918336) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492573) (lf 127552476479496) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569869) (lf 123158389948512) (lf 8781587036667273412678) (lf 51131384569869)) (node (lf 4362592303) (lf 1008911876090232860) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 76973800456204) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260687) (lf 7674737324360576057356) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113757855906) (lf 1026926277485690944) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 9150593953745941037086) (lf 1679499) (lf 1679499)) (node (lf 132507057873069) (lf 114357195898948) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506497) (lf 1044913185855406094) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 8191345238716696985614) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1135023663659057236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 8412553059507934543912) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 1062958375723958342) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 147336437276676) (lf 83572212072472) (lf 891797393312874522) (lf 147336437276676)) (node (lf 417811) (lf 6420178589958019465240) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 8486529190285791756334) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 666607520231620616) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 864777999202385950) (lf 8560181066288524214332) (lf 7895918115861830975622)) (node (lf 4094124059) (lf 1008898681950502940) (lf 4094124059) (lf 4094124059)) (node (lf 9371950412022486253726) (lf 1080990369439334496) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 8559928838321111941132) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095695) (lf 1008901983371526190) (lf 122059750096976) (lf 12819095695)) (node (lf 8657575999) (lf 1117018059967332380) (lf 8657575999) (lf 8657575999)) (node (lf 9076870067985174806694) (lf 936847138313863182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490079) (lf 9396289548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3539297) (lf 7305649324896429572116) (lf 1089541)) (node (lf 828755251310133384) (lf 1117015865977405536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 1117024660258488360) (lf 14966972559) (lf 14966972559)) (node (lf 132507192107241) (lf 14764925020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171593) (lf 1026927927625547800) (lf 936833393478991898) (lf 1171593)) (node (lf 134702859460773) (lf 6862999526919656341528) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 8265096207105371308084) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259515448) (lf 738665114269679624) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 828746454143238280) (lf 94569275416616) (lf 108860241657924) (lf 828746454143238280)) (node (lf 68723839311931) (lf 837765192095219740) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 1135043461646352504) (lf 15504023779) (lf 15504023779)) (node (lf 70927023611969) (lf 84671790792716) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1335331) (lf 954870335466537012) (lf 127558113624156) (lf 1335331)) (node (lf 56630687883271) (lf 1080956280149180446) (lf 56630687883271) (lf 56630687883271)) (node (lf 136904835915945) (lf 98416626008090) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 81373390077966) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3342701) (lf 108861583835156) (lf 1105927)) (node (lf 103365704188044) (lf 1117019164512288870) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698569875) (lf 131954281644096) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1062977067421630568) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 95662008287260) (lf 11006410788) (lf 1220629)) (node (lf 1564851) (lf 1080969473886257176) (lf 1564851) (lf 1564851)) (node (lf 139103322218701) (lf 8486511182484352008250) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599019) (lf 8191246156226359771144) (lf 16980599019) (lf 16980599019))) (node (node (lf 981886983952621706) (lf 1144021519011135528) (lf 1062970465587003460) (lf 981886983952621706)) (node (lf 139100906021037) (lf 1116991671687872540) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304034852) (lf 990890333439754248) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178761) (lf 103363488743436) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 1026922978950807610) (lf 1044956068419797084) (lf 125905692565667)) (node (lf 7046995977) (lf 8412553054010376405022) (lf 7046995977) (lf 7046995977)) (node (lf 1007723) (lf 1071955128611618852) (lf 1007723) (lf 1007723)) (node (lf 3359035) (lf 8781388847497343172622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 130851816718356) (lf 13356032135)) (node (lf 131404458745999) (lf 711652306021744664) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 1144052855360962684) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389599349) (lf 5682236760618164142088) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 16107266076) (lf 122056797306916) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 783713199668314140) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 1080989267780206656) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419772) (lf 8191345235418162102280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020038557708) (lf 16107536523) (lf 127556637229126) (lf 10478164998020038557708)) (node (lf 4228341791) (lf 1008922871206674460) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 891789700019830796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 8560181039900245147660) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855876) (lf 131954483134528) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 9150611968144450551838) (lf 1695883) (lf 1695883)) (node (lf 132507057823949) (lf 974916) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195205) (lf 8191246159524894654478) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1044913187466313742) (lf 1597573)) (node (lf 2751766537) (lf 1035945575126450262) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 1080969474959999016) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538449985582) (lf 13959618640) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1171471) (lf 711652308504789016) (lf 1062934181703090202) (lf 1171471)) (node (lf 1466515) (lf 8264852997332330070040) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 1135039059170656302) (lf 8255168603) (lf 8255168603)) (node (lf 9298276040562678857908) (lf 7674539163777948139528) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261021641035644936) (lf 1008893187278503966) (lf 122058407919676) (lf 1261021641035644936)) (node (lf 105016045559963) (lf 1116985074618007580) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329681) (lf 1144046261780856928) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578824383) (lf 6936642381429482881036) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140077751713934) (lf 131953073414190) (lf 13959692368) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 1135033558256893980) (lf 12953559225) (lf 12953559225)) (node (lf 57731273498665) (lf 1044933529370951694) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309861) (lf 990868892426141708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 846758098370002964) (lf 1409392645)) (node (lf 1044936279962452104) (lf 1144037459983581280) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 1035923583350390830) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990184) (lf 16577790056) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1712269) (lf 1116999920173121560) (lf 129752707727386) (lf 1712269)) (node (lf 9002857885867424759972) (lf 8412526029114077249560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057749) (lf 1080987067951611956) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 8560136001704948105224) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50029859676187) (lf 878304193193394216) (lf 1044949469739221060) (lf 50029859676187)) (node (lf 35738221977629) (lf 1026916379263352860) (lf 35738221977629) (lf 35738221977629)) (node (lf 8634112179769926238370) (lf 806222407751811080) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926620958785) (lf 8707556834106585333772) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11208532131) (lf 1026919680415924276) (lf 127558247841886) (lf 11208532131)) (node (lf 963883583311200390) (lf 1008900885134966814) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 98417297096740) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375413) (lf 84671925010446) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 891794098670321684) (lf 4764803079)) (node (lf 1062952877763625100) (lf 136355549110392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 1008923975818674262) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1112519965682810988) (lf 2007219) (lf 2007219))) (node (node (lf 29138736029701) (lf 102263909990428) (lf 90168543969316) (lf 29138736029701)) (node (lf 1564823) (lf 8486511163792654336024) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703500) (lf 8486529196882861523002) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816731) (lf 114358336749576) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025429) (lf 107214464712756) (lf 1071984262045827140) (lf 33537051025429)) (node (lf 139100905971885) (lf 1008908577555300380) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 1071955126732570632) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195149) (lf 891789696731480076) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 1116999922454822970) (lf 125905692598437) (lf 125905692598437)) (node (lf 745539) (lf 1080969474288910366) (lf 745539) (lf 745539)) (node (lf 16040943843) (lf 891816085010481203) (lf 16040943843) (lf 16040943843)) (node (lf 3522875) (lf 103363622961166) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2751668233) (lf 3375485) (lf 8707854076080038838292) (lf 2751668233)) (node (lf 130854635823246) (lf 810731499300290584) (lf 130854635823246) (lf 130854635823246)) (node (lf 12618104422856248672278) (lf 8264979110216524578862) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 78074452492296) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 138547794247708) (lf 8707854084876131860516) (lf 2080579607)) (node (lf 12953526453) (lf 963857187447488540) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 9298276011418640646208) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180221) (lf 8560289124092278980616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915343) (lf 136352529481848) (lf 8191345269503022563398) (lf 52228882915343)) (node (lf 12953575611) (lf 1026938369496236060) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 12013633548) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490073) (lf 114358605185036) (lf 3490073) (lf 3490073))) (node (node (lf 6912548903) (lf 1135014321366990912) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 9298275992726942973982) (lf 1794187) (lf 1794187)) (node (lf 132507057627309) (lf 135805256138820) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342661) (lf 114358739402766) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 936826796409225230) (lf 155655)) (node (lf 11342766243) (lf 1008922877850550356) (lf 11342766243) (lf 11342766243)) (node (lf 15906611405) (lf 8412499016312405999656) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 1112503470458011718) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155211) (lf 3539325) (lf 7674584209669826576410) (lf 1155211)) (node (lf 167130062766120) (lf 1008889885857382424) (lf 167130062766120) (lf 167130062766120)) (node (lf 118211661586583) (lf 8265096203806836424750) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 639585922467348488) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671562903) (lf 94568604327966) (lf 12617023548) (lf 10671562903)) (node (lf 12953526425) (lf 1116979577059786780) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579599) (lf 1135039061720793172) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104127525053) (lf 6936615359831718608908) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551960982613777367054) (lf 878300895061114926) (lf 8560289158177139441734) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 1035951066443415580) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 1062947927746248716) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293467) (lf 8781587004781436207116) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3162463) (lf 7674539170375017906196) (lf 1204363)) (node (lf 92919941079177) (lf 1026943869671735392) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 9298167911833444024360) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735759) (lf 1112511167710609488) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1216014783430647814) (lf 878297595049787416) (lf 8781541976481743814682) (lf 1216014783430647814)) (node (lf 93091568007182266614972436) (lf 6641584554839210524696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 8486340042399976734772) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 693629117995892744) (lf 2040055) (lf 2040055))) (node (node (lf 10268893333) (lf 131954482855966) (lf 8560280145480326545468) (lf 10268893333)) (node (lf 1126004373065261234) (lf 116559775957020) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212113) (lf 9150621013826612281444) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148553160883421374) (lf 8117234002149041668108) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1843359) (lf 1135014320159031342) (lf 8560289163674697580624) (lf 1843359)) (node (lf 1630403) (lf 1144050653250650140) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 806234503185203220) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162411) (lf 1044912087954685964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3506535) (lf 936830091722784788) (lf 4630814725)) (node (lf 163834346455074) (lf 1117018061242564708) (lf 163834346455074) (lf 163834346455074)) (node (lf 1080987069898670284) (lf 864790096044884020) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958563) (lf 15972884590) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 86865915133980) (lf 990876589007536154) (lf 10134659219)) (node (lf 319511) (lf 7896044216647034552344) (lf 319511) (lf 319511)) (node (lf 12839366271999406669852) (lf 1135039059573309492) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523849851) (lf 999873890375729160) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404368998033204142098) (lf 1026913083346157608) (lf 14898937924) (lf 10404368998033204142098)) (node (lf 11658900736126696767540) (lf 864790088797028380) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 57731139018789) (lf 135798813392904) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227907) (lf 7674584201973245181964) (lf 3227907) (lf 3227907))) (node (node (lf 10773348921001831055364) (lf 1116999922052169780) (lf 130857453863016) (lf 10773348921001831055364)) (node (lf 7047012421) (lf 6862999530218191224862) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621449384) (lf 936838887815667748) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522869) (lf 6936714440123032567822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3539315) (lf 8707800032884510294036) (lf 10134560903)) (node (lf 909359) (lf 139654084452478) (lf 909359) (lf 909359)) (node (lf 121510330785941) (lf 131956697563236) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 630578719186059272) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371454885892) (lf 116561319460892) (lf 114360215797796) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 9150611964845915668504) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1135039059975962682) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 936823497874341896) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 116561320181844) (lf 8191291226307494019142) (lf 33537050976269)) (node (lf 1135011022429913260) (lf 1135009369000722460) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229092) (lf 806234502648332300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 1044912086343778316) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565637) (lf 963877535526600768) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679555) (lf 8412724190796216795166) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517284) (lf 135802974158916) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375425) (lf 9530015758) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 129751902421006) (lf 548883)) (node (lf 11745419399) (lf 131955623551060) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 8486313014205142695976) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 16577511494) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 147336437276676) (lf 3277185) (lf 103364428267546) (lf 147336437276676)) (node (lf 434227) (lf 1116976278524887064) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 9150593962542034059310) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 81372987424776) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 810734803673841694) (lf 103362683502652) (lf 10671546503)) (node (lf 16711622809) (lf 810740295393411100) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 1080989269927690336) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548160517701820) (lf 78074720927756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966579355) (lf 878307492130979886) (lf 1062958372301406278) (lf 14966579355)) (node (lf 17114325151) (lf 1144037459110920220) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 846775145766289422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490077) (lf 127552744914956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3440993) (lf 8707556838504631844884) (lf 1597587)) (node (lf 128105521160357) (lf 131956428505155) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714439) (lf 9298185926231953539112) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 1071971068510322768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722761) (lf 954870333587488792) (lf 8191291202118238208026) (lf 9597722761)) (node (lf 101716973625493) (lf 9150341748868272947224) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 7822284277342989189172) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 8117306057544056471560) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 1135014319085289502) (lf 999907975236206660) (lf 12416393365)) (node (lf 1548349) (lf 136350985551900) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 1117024664419237990) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023841345) (lf 693631312992616460) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15101075609) (lf 878304193998700596) (lf 1062963869859545168) (lf 15101075609)) (node (lf 11953940565910645915652) (lf 8264898036627138740254) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608659625) (lf 1112503467102568468) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326251) (lf 666610814739972110) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 1062930883168206868) (lf 10000375941)) (node (lf 130304812884133) (lf 1144039659006836836) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 1008908582655885370) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 1071977669606621276) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 11543863324) (lf 103365099356196) (lf 14161207443)) (node (lf 1515687) (lf 9150422813661565763608) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 1080969476167958586) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833403) (lf 7674737322161552801800) (lf 8523833403) (lf 8523833403))) (node (node (lf 120409073868947) (lf 131954482937896) (lf 1048644) (lf 120409073868947)) (node (lf 139101174472891) (lf 1026919677798285340) (lf 139101174472891) (lf 139101174472891)) (node (lf 107598678076773038304280612) (lf 9127223304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 8781388846397831544844) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063587) (lf 878307492936286266) (lf 15972958318) (lf 99517145063587)) (node (lf 7047012361) (lf 9150395795362336374814) (lf 7047012361) (lf 7047012361)) (node (lf 7449960547) (lf 11006828580) (lf 7449960547) (lf 7449960547)) (node (lf 3473719) (lf 90169483231246) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 122055723565076) (lf 11208351879)) (node (lf 3154436111) (lf 1144050657881211000) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269653364884) (lf 139654084264062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 8117197971152999383048) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 125357412614172) (lf 8707800041680603316260) (lf 810731505810817156)) (node (lf 8120639541) (lf 1144046256949018648) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 9150593972437638709312) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 129751499767816) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10478020865789331144716) (lf 125355869429860) (lf 936857582734803014) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 1026926274868150300) (lf 4362592287) (lf 4362592287)) (node (lf 1099008067021611172) (lf 135799081828364) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293455) (lf 108861046964236) (lf 3293455) (lf 3293455))) (node (node (lf 8412490009117514285188) (lf 1026927930309902400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 9298167906335885885470) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 135803645329476) (lf 139104127639781) (lf 139104127639781)) (node (lf 3522881) (lf 1071934784022282254) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 8560280120191559106574) (lf 1138821)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 8486340035802906968104) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538450182222) (lf 1071965574978715718) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11610988677) (lf 83567380234264) (lf 936833390257668122) (lf 11610988677)) (node (lf 1482931) (lf 6641539518842936737816) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 9150611976940543574062) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 6051225685288554807304) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 878307491057238046) (lf 8781541995173441486908) (lf 1253401)) (node (lf 4228341787) (lf 1026913080728420380) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 9150621011627589025888) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 8781289767206029213708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579343) (lf 1008913530592428078) (lf 127557308317776) (lf 14966579343)) (node (lf 8657575997) (lf 1135032458745249820) (lf 8657575997) (lf 8657575997)) (node (lf 1908841) (lf 1112503466699915278) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 8191345237617185357836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3375461) (lf 7674584206371291693076) (lf 872488965)) (node (lf 1044936279962468516) (lf 1135030260728823904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714383) (lf 1144046258022760488) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107217) (lf 15570108467) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1712271) (lf 1035935126880305176) (lf 120956614574106) (lf 1712271)) (node (lf 134702859460757) (lf 7084360455804573614104) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675162) (lf 1080980470881746996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 846751501300236296) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 107213927809064) (lf 13959299140) (lf 1269787)) (node (lf 33539064504349) (lf 954858784151683100) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772459235) (lf 1144050660901109880) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590881) (lf 8117261023746805940236) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 303139) (lf 963877534721294388) (lf 129757136912476) (lf 303139)) (node (lf 127008023109831) (lf 9150341752166807830558) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 135800021352474) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260721) (lf 8117234003248553295886) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 8117459186528457113620) (lf 1006706695)) (node (lf 129754989961380) (lf 1135033559263707238) (lf 129754989961380) (lf 129754989961380)) (node (lf 8043744303020015894674) (lf 1116998272247857216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 1071984266676387944) (lf 2056437) (lf 2056437))) (node (node (lf 29138736029715) (lf 107214061027356) (lf 990882084149559332) (lf 29138736029715)) (node (lf 1466535) (lf 8265105198911463276568) (lf 1466535) (lf 1466535)) (node (lf 1008927827197329612) (lf 1080987068354265146) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16980599003) (lf 8560181037701221892104) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983751221386) (lf 95669055479854) (lf 1071977664975962180) (lf 981886983751221386)) (node (lf 106115557138605) (lf 1135006070465789980) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132963) (lf 1044933528968298504) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211529) (lf 8117414146134136815628) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436579) (lf 131953878720570) (lf 1044957167931424862) (lf 125906229436579)) (node (lf 7047094281) (lf 8486340030305348829214) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 1071946879254511652) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 738668412804562958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 9933160468) (lf 7305658333200028598407)) (node (lf 104465350049934) (lf 756688302966538264) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 8264952088618760306734) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 6051171642093026263048) (lf 8121131109) (lf 8121131109))) (node (node (lf 954862087049461892) (lf 16107724828) (lf 127554355527716) (lf 954862087049461892)) (node (lf 3825541145) (lf 810734797835190300) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862875) (lf 1117024661869101120) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658288700) (lf 8560280116893024223240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 16107536451) (lf 129755660517446) (lf 1302559)) (node (lf 8523341883) (lf 131955623100444) (lf 8523341883) (lf 8523341883)) (node (lf 108203214755541699262988326) (lf 936847138179645452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375385) (lf 8707754992490189996044) (lf 3375385) (lf 3375385))) (node (node (lf 1368103) (lf 1116998270033264704) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 9150620975343705309214) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 2023492) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227973) (lf 8707754993589701623822) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3195229) (lf 1071934785230585870) (lf 1138823)) (node (lf 7046766629) (lf 131955758227542) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 8265096200508301541416) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 990906273405468723) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 25840603750407) (lf 878288798956634136) (lf 1071941381092048922) (lf 25840603750407)) (node (lf 1482805) (lf 8412426949922274918424) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1144046258425413678) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 84671522357256) (lf 991351) (lf 991351))) (node (node (lf 1261038683667218452) (lf 1008913529518686238) (lf 127555966140476) (lf 1261038683667218452)) (node (lf 138001528627387) (lf 1134999473395925020) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010313297) (lf 9298276029010826690656) (lf 70925010313297) (lf 70925010313297)) (node (lf 140203773386943) (lf 666609715228344332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302681) (lf 131954482987054) (lf 8560280156475442823248) (lf 1302681)) (node (lf 106115624304824) (lf 136355548954652) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121032807) (lf 1062947927880466446) (lf 8121032807) (lf 8121032807)) (node (lf 3326245) (lf 8560289126291302236172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 103364025614356) (lf 2483134469)) (node (lf 3959808035) (lf 1144037463741677664) (lf 3959808035) (lf 3959808035)) (node (lf 16174948559) (lf 131953073684526) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587536) (lf 15839158380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1712265) (lf 1134990678310223896) (lf 130852219371546) (lf 1712265)) (node (lf 9002857885867424759956) (lf 8486313005409049673752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555767837) (lf 9150593965840568942644) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905708437688) (lf 891787497708224520) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 32437539397651) (lf 878307491728326696) (lf 1062963868517138500) (lf 32437539397651)) (node (lf 68723839311925) (lf 1035923578652311580) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 806225706286743560) (lf 1876069) (lf 1876069)) (node (lf 14167680482238421467200) (lf 8781343810401557757964) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 15235063971) (lf 1026927929504596020) (lf 129757271130206) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1144008873956327454) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 135800692441124) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391797) (lf 8117261024846317568014) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 114359142055956) (lf 1543626759)) (node (lf 1433647) (lf 136355549569144) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1144031964640034902) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 129754385612908) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 107214866432028) (lf 7674737337554715590692) (lf 46732801155093)) (node (lf 2023615) (lf 1080987066072563736) (lf 2023615) (lf 2023615)) (node (lf 1135030266232471756) (lf 1080989267377553466) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816699) (lf 8117504215927661133832) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069845) (lf 102266125246522) (lf 127551939608644) (lf 51129237069845)) (node (lf 864795044787683500) (lf 1026922976333217820) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 130307766132901) (lf 74775381041160) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 936825693676273676) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 1135009370007896122) (lf 125906229469349) (lf 125906229469349)) (node (lf 876611) (lf 8265096195010743402526) (lf 876611) (lf 876611)) (node (lf 16846282987) (lf 891816088298897468) (lf 16846282987) (lf 16846282987)) (node (lf 3178813) (lf 8560136005003482988558) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 8781641052375011262484) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 837753097467166744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419007622332438) (lf 8412553062806469427246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 8117206978352254140424) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910023) (lf 138551552344092) (lf 8781650068370359042084) (lf 1677910023)) (node (lf 12416622761) (lf 1008893184392282140) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 9372081002112122585152) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067049149) (lf 8781650052977196253192) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882882575) (lf 138550008963196) (lf 8560280150977884684358) (lf 52228882882575)) (node (lf 12953575599) (lf 1035945568885194780) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 16577036300) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522841) (lf 8117504218126684389388) (lf 3522841) (lf 3522841))) (node (node (lf 3154436131) (lf 1144019867797536832) (lf 3154436131) (lf 3154436131)) (node (lf 1925259) (lf 6641611585233067819048) (lf 1925259) (lf 1925259)) (node (lf 139104127590605) (lf 130853897093188) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162443) (lf 8117504219226196017166) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p35161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf148bd531b804e0064205809a840f0e9c8f582e5077e0f0410383f5085a00cc229848ca63308cc0988084832306440ca82e490a707f48ed45139052214a287c51307e2143a94cc3f307f61432941c6270c421002538c10d091929b6354838925051c963548724864b0a6419249ff93be1ce44ed49fb94da29c44fd872b13fd29c6399873914e129865308a5ca4e34c644fbc9f7253249c45195319834e4c5e48a892d0e7224a298ac52909b5201e40383e2901f1d943f2880e864b0e1c19246bf8d4e1afa989c95f0276241a988c31502c223723acc8690eb14b3e96788f88d871a9c36152c584ee08443164889a58a2222987c769109b21ec426521f8d4e487a986c30f243d4c2e474872d12014c2634693078b7a4c02925c02b0052005c00f83f50212492a18dc29102760c6a982c291063524c61b5837112261f1c4985303911622224fbd29913ed4c06353830d0d794bfe24f817d028d4bf606181468feb21ec3fa52fb8e0e136a97cc1470f021d6a97bc44b091d1ff63b287e50ff91fbe3f787f1110d1f0643887c0a5eb037c15247d591161f52979c38b04ed4bae9758982a5e3058c81152ef8b66082a976c08b06a64982975c9630e6625ea105c20b0b214ba694382a4a5cf155c33852e581be413294dd29b054949fe353830d24fd4b8e06c92e1a5160a9296fc6a70b761af296ec6a724fd4956148837502761a7c17d80fd24a94a7634f82ef25390a061c6862904120a0296dc6a7061a1a242de86bca5b3199c38652d7871a18ba516ca2d14ba1cf44f952a18d224a82953c087254d4b5618292b187060e7a928d2b124a12996516873114c9205634f867923de1adc9628814a5771a541605255830a0b2492a8792a5634ac495d52d382da410a968c16b1e6d4b3e474873711f94b0e39c89a48f8f0e2496147518ea21f1a152c28f05494b3635486d30e414b2e4408810a5934acc09052c7852e0d6417e8695057d4b16445886a94c3298439c89f28f4721843d152c381164b0614c86df06594afe043825b010e00a400b85f703e2095295ec0e1097e04ec81552bb93fe1cf451e52b98fd621be438886ea55f022495752b78d221c3295ac12325671d3c43a42c3852e0b0a958c7310e6627a2957c62904f54ab6045928f85324a3a955c6d30e154aa612a860103e14a8e14b82fd057d4a5e9519296a54f17ec12d52a58bee07c2951c7310e7a27fc4b189f30da617ec38552a18be61c2a94fc35906ba258c39e896aa53b1adc151929b8f7e21b294cd297146e1ce44f452978e6e1cf44fd529592d61cdc4bf5277871e49da810d02102c64102949c6950e194a460ad8f968ef721c43bd528f86fa0c9293bc08b0112044493b484590c22112946c6a70d1e0c0c35e528ba50e047a944c8810ef1218e3bb811e8ea71d4c4318652a50f1efc3bc52858a6a16423dfc8810f7d4a0e36f87248f931d4c3e482c8907f222c41f5281823e484616492110eed49fe34486bca4fb19a4172527b8da619c293cc69905811df608a82e48e9f1d3c3be52778a1206728f4c29923d149d614c86a90dbe19c215ec29705790b0614b82c0a4e7021c014801703e207bc1ae825a94db29a4536872f13ed47a636f91e8a4e31cec534526f84b20d5c0f8526d8b9a1792935c88b102909f6369872284f709ec16d827ca4d3042409a5267837a08523bac85b0ee949962258470a4c712ac0a94711831a06240ab8299064e197c17242bb852e0aea387c7110cae1c3a930c2990db20caa92fc6ad0212112c2464ac195aa2b0419e8a8c8d830a64192453b8d4e1b02106c6ab041a14ec2c7456f8cae199c23745698ad219642b74d3599ee34d43978d36a4bb1a5c2b2430b861608ea427c84f0fef21a43fb525b860a08ec92cc2db073d12063528480a4af0c24361525590e21f321dfc3a7077d494e353830d0d8549465368a330e6a27da23ac6ad0c42100422885010dba123416e872488db11b432d8474a49f195c333846aa49b0a7408591ea847b0c2c14e810523d508e611c82cf0479492e08381050a1a0ff4019524981da11c2923c30f0d851b0618786c09297167c2d5894aa48b1a2c35d5243822214241c7848d0cce1c92920c03f247f024491ec28924771d7443d87b2a47321e43d352378a86178a91ac7610f5b216c410474d8e9a1eb2919c5d7080148c609680ee8e931d243fb479d90521e72917c4ad0ce148b63808670a457029c8fc82468f5321ec3d4522984da029a913c0a723f347e43d45225896210028fac03f23ea0242911c4290c5d1d163ad87450f4e48862e88267048d487e34486bea43b011c10f8547038d486e1868234a433220443247498e921d7c04852178f3221ec3ab52158b9a178a909c2c90f7a484644587c8a41f0f248bd520d8f4e21e43ad520b80c6029a904c769014d481e1c786d323d94816053920387b6091a900c0a723ff1d6c3b3c8790ecd47f609582e48f0321e43c051fb8f0647e643d8768a3ef214c4148762a3eb071c3af879b90d21e6a8f9c5450bc547c63f68831906620c28f7c44908f947b635484ff0e4947ae355820b05c947a61c4832c86530e2436f8328a3cf10dc05651e583a20784019462b8d5218ac8f1c2110b294786697859d1869477e105858ea3bb042424651db8a6215d28ecc1cd03b600ca358c69f0d6131a634f86a318d1) (ReplayFast.packedGroup 6 0x2b29fdc4b30ce14e4e9c98090a7f3101c30393918e021bec9ce93910ce14fde02981ef005a03c29fac75b0ece4f929f9c45f01c921e63b1875b0e9a1d9c43c53f1807e06dc3a28094a7df4f943b4875d01254fb6228850109194fae3ad8094a7d347fc04a472987121b7c39452e78aba4b9a9f3c5350b1d4f96132920aa407480c98c53e387ca0fcc30553e1908a1f329efc44b09194eee21193baa7bb175c31a860aa7b710d428851fd826647f29ecc48902294f5e3b2808ea7ab1a4c38653d38012028a2f3c54b036e179c9aa8246821f042c0878032a7a31d9c052476d8f0a1db405253cf81be01fa9e6c18d02ae0c9c3f886670cae11c426e53cb8d2e11ca9e4c6ed0bd14f1e0db8246a78b16041dd5225886648929e1c06b00654f0637685e4a413099490487a90b9a09943ff8011048d4efe132922724914d262199348a77b091c3d78806a777015c9145323837e4c8a9dcc5710b854ede1388246a76b1fac1cc53b3892e201a9d8c43100e2097c05653af837a00ca0a4c49902914eb60b4803d01294eae22f83aea753014c9d4536b90ba186a9b2c0c902a54d862c0862e825f015c0524127824e04bc1725337885e0ef2991c5590afa14f298cc057014d4be6218807101594a7606480f0a513024400080a6a4931734900c265049147be36f8389064d476e136920a911f05f497f80070149222e01680ee9103172c136861c90ff16041df487b80ae480243cc0a70012091a0ffc1ff03f20a22388c08b0e2121c6044932288eb189c23a4869807a4be2433c67b25392196025931890c310cc9b248538d46214a42dc69b2491215e35191da8aef1a8c2bb45798d4615e22bdc6a30af515d63518574875f0e8c1d7447d8d4a11f2419c6a523dd1ad634f86b48d671a7c35946b78d3e1ada23fc6a508fd1c5e35087168e331a8438c42a9851e0aa2151c28f05450a9e14782a68fe30a649b047e5a6d6104494447dd8fe21f723d2c7f10f491e5e3f887968eff1fc43bf47cb90e21f2a3d7c7e50f5d1e7e3f2879e8ee31f943b847ff90f61ffa3ccc87b0f31206e419881a902720cc409478f90661e3a41dc861107520e644088649053220443f4827910220e23ebc8810fad1e2e440878a8f23222c3c847e390521f8a402c85b111d1d1e43487468f9f21e43e7474390f21d0a401c87910ad200643c88268ca7219c32943e390060f8a3ffc80107c51f4640283e28f9f1ffc1f142c98fa20b223e6c7cf05911f2e3e682c88e971f2c16440138e96004a3a3c74700251d0e3a18012a4171074905530d8d4e4c32105c6ab04154bbe35592ee94e3114c538427d8d5209f296fc30d25bd4a163559284a4c7022c93152438d52490a923c6a7248d49163539244a4af1a9c92b4155811605520a8c08b02a1055e045815682b3022c0ac43c3874e0f0a1ddc3a70775479e04491e6815b022405647218d521c82196c29906590cae14c832a8e531aa439447238d521c8a0a9c08b02a5115e1d484568137021c04d46bd8d4e1af235dc6a70d751c9e354872681a70a7406942bf852e0afa2c8c6ab0b21478e35591e28b2b1aac2ca458d8d5616328efc6ab23bd163e355858e8b271aac2c943c1874e0f021dec3a7077914f61d5853ca3bb1ab48ee448b8d5a122a249c6ad09251236356848c89231ab424846638cc64cda498c36f12614be60ad80c325f202529d4c2e5025e0abc07753a7885e10029cec4a927394d0e0449342a74b0f941f884d690bb20a442e53a38e2a1872034c06700d20b929d0c5cb0c394e7e37984c8a4330b2432992190f9507d611782e483db07d400d81eca73b129c338536ba6d6106420d91a8a73708cc1725399906a1f4e16487f10fa54e5e1cb919c8f0721ec3c15395809a08c40fa53938eae1d7643d875ca7230ea4200510fa2121bb4887432985320ca29c7c9eb14021cc44fc48219042216c3fc50c3894a135a79cd0c31f2e059479c50c382c205b4861534383164d0a9c6c6dd0e494e2e37985e4a71300dc111809124760a329c3d23b0515123e356865b091d4db6338936d07561002421c87110851eee3f287baa70b052c006824aa7070f3c7c1486590ca194a9c0c02303d51e564198794a6ff14fc2f1537d804a10029bdc4c726f3207c40553778a4e100c9bac4a509b54dce31c84468ee721a43b9537190de20ba40cc87110314dbe1048278864f0a6419352f78d5a4bda9b6c5df0bba19c298ac4a526294dae944916d083e459a944c41508264622408d28910214da612d8c54a6cf00bc20053658e3e14429b1c8c9034a238a9b0c6d9064d4d7e1d58670a6bb0994145535b8a3613229acc29f03954d5e182839ea69b0f6c9a65355a472212a97ec3d925f91ed63da82888fc3216c3f047658fca1d929a9c12d01e14d463d9828a8f4f1e9c43c87b0903f21ec40f534f8d5a123a9a6c31504914d2e2528510a69314a420484a50a22135c26d871b268f1a4c385534581164d0e0649262a68300dc99d533f806e024299ec7b910194cee1ed932ca6731ab4354850aa66f0b5c336858e8d731ae43385335855607c23c2c85b0f094cce13b8632a663087c920532f83820962996d32501214cae379816d0bca47dc049532987ce0fb4993c29d053600ca992d1f70bc94c8e0c891e6a63f00dc98f5321806e097c98fc223247d1ee641487b8a63b)) (q (ReplayFast.packedGroup 6 0x9449ee555d84ca4c7a410c821098952e62af8608a7af1324419d3d7104911be349846e858b0bb4a5c4125820620ca08ec125058a0472aadc2ef0d6950be039942eaab3223c3ad5557a776472aaaac8770d6d016e02d87c8902f13bc40b55418b4a1ada224c44908c94e9e3d182a6956f0c9c0ab4a81aa822a0406d8ab6995f4664aa8914a956f03646574a81956e2a02569c3a7274d2ade55b80e115a5554e038843107794f1621793c4aaa30f4c7774b6f96d60eb45b7554f82124d3aaa6c1f104ad4d763dc935caa971adc413886ca6cf4d9c0ab5549802a50d2aa3c05301ea551601681f0aa8709b4144554195022d1c06f8b6aaa7f05f4097553da242152c883553b8e0e1c142b2553989a61a4c384553789fe0e3c3935485a69e52142464c478d3e0bec07e87ca988b31146238b2106622c92623cc4506660cdc6234785818600f43c2814aaa6b1604317827700e212341e14c459646311419e8c4caa6745dc8a583c52331312ea998c5918960cc46295533aa66313419c8c46aa670cd419f8c44aa6354c48b183d3225554c61e483cd226d54be8a5917707923bbaa96c28f066e219aa95c3b322e954a60208090aa4f105c0535525aa4a0f441eb8d44aa4b355c1e98dfaaa47363402b8d40aa1f00ec01c8dbc9a5734aca878ec0aa43202421e488f8f021d9c210888eaa3f155c9ce551d821a00ca3c2c7850ec20252a8dc6ab0d5218caa8cc0570145545e981882caa2b025c12e804d0181544e20b80a8aa23012c02780c0aa1f0f541e7912896bf2e5c5a7833916bd519633d9464aa1b1d444434b998b422e62a85c3fb07e2542635586a90c59541e1e583c7226d541603983beaa07014c077550187ee0ff416c8077264d34ae1e583d71da1337e5848af706722be2661cd2b19be0ce466152ffa83647ec97f547980a603cc078829728f153fe1e883cb225553f6a7e8c350b5234a2a7ec5ab0b4a30aaa7dc069010953e611880c0a9ef172c20a87cea7a34f443ad54f582d24eb4a79d235098d137e24b84130ffd136626c83e909bd4f4e132828b0f661ec43d4876727a6519aa78c28b0f661ec43ae87670122000405154ef8f5a1332992d325012953b6258818f0a1953ae41084ca901f203c21e53cda79a054aa74c7630ede024400080a4a9cf173412554e582c6538e020808e8c2307ac0f785b72519182630483eb0c2153861e283c91db9537e17085908c930404176811f0eee1de493587bf08fa192415254dd89620552a6dc0fd02451b5636a86d7080153662cc8856a9af005401181f2a9ab099c12454d380d621faa68c40909ad525601f85452929533e3698708a99b19ec35b54cb871a18a413e54c98cf2047c95986b4a98f1cbca62c3710731530e32b865b09f2123416e8724a983188c39354bfa5061c8aa5ec6550cc211c2a5dc0fd2973037c08f52b98e720bd435a92b9073152de2eb860ca96b1b4c39254b38c7652c62028446a6b7125c9ad547b82fa127ca3d80a4a95f1294a56c433080152ae01f8090a95315d4327847ca5330fcc94c850b071e1c8a3d1c7a30f85517ea2f9364a94f194423e54a587f6182aa51c4ab09ad52861fd84d6a93f12c49b2549d8956055a2e9c2c90f9a1e5442281850aea12642e987ce87c70f8c3d684c4a937063c9b254998d4e1702a07c6110c161b54a07540b8962502aa4bc7470ebd1e7e3cf8854a3eb08848fa41c7836e071aa4ac5e3292747dc048549189321ffa9edc19727b5523e01e8090a91b0a24054948b8ece1ec2a44c2650ece48e491494878012519aa42c42d077d520e0108084a903015c92482650e9a1dbc051547f883a4efaa3ec5d70c6151ee3b88806a8e31a64a385479818e0b929b5d36b0fa151de373860ea8eb1f4c43b5473808e152c1d7547183ca0af2a37c5cd0ffd51b613680a8a8d70994122546984ca519e2e68246a85b055ca168152a453108c914546585de1acaa31c4db09ae1a4c36a8670a8c31b7c1c4c3890e45517e1c38156a44f489c9db545d90521bd2a2dc84d28a151669db91f92415515e30d885d0edd51563c28012a8a7152ca28c5cb0bc54e6e115939aa89f173491b544d883e1f3aa25c301057d51261d689eea88f09cc13a82e4a88b119ca08544388a64d3aa20c0c902ad50fe21a8400a87b10040ab86e1064d50ee2418456a873075c01947dd8f7a0a8a329d3050fba194a036c06d286f01bc1724817889211f423292cb102d50d601181f0a86747e40545425874e5092a18c12905c950be03a82e4a5fb4bf405253e9a7d20292912c5d701164892a16c3870fe121fe217887ea85709940db9204a4330c5c18c921881af06dc0e280d70e8d50a62c085c2a84f102c1288051013550962eb93a68ffb1ff49d55423811e1dd43b054218d1e5002a0fd26302ae136c0c687f0a83b05f44345415a82a482aa0dc42102fa02a2a0cc08b019203bc0e78032a82f03bc34d80f0a82b1da4a09c75d012150462ed940f8bb219c2a06c0ef01e21a6c15e540b831e054aa04c0c302b64bfa9dbc5d1036e4eda9acc459075a4d6407954078ba24cfc3b28806a45b101c20084db0bb648b2a02d39d0ce2176c20053ff811210dc31a85d70abe4ffaa01c66b09194d862eb842f0c6a4d822bfc1bf0afe14f2a00c3030d7d03e601681ee81e703e400c80f2a7ff4c8c9fc53fd8316) (ReplayFast.packedGroup 6 0x1d6c3b387630e9a022c00b801f04ca091c1ed9319010a3a7a2e9c0870ba6096a181c303057d03fe07f93928ba702543f18007053e021c04495d506ae0d4444a88e105e609640ec81e50566232c2e9827b0506234a2e9c8e111da23d446e836b05221d8c3a6875f0eb6174c14187630e9a519a2e9c61311261dcc3b383fd07da022c85e8e4120e6223c13280c301ce091c469874708b20f6c312805f00c2137405488f1236e16742e9553d812a1d8c3ce829f010e07040e4853f2a7a5754467825906a20d5c19787e301125774af0c27b2b9957761ff83ed0c0e18d494695caabb71fa41cc553d812a1d8c3ce829f039214fc0e281c10fc60ffc1f6808b2bb6577c4bd85a72bba5784af186570d2a0cac307895f062a54f2af1c53f03820fb404582bd059a1b044af83152a7a447c9ee9122abc31f8c04a87630e9a4edaaeec7630e9a4edcaee55df86061a3c15e55dd811642fc29f83ed12f6169c85d93dd217a152c84c55db8382021c12a542389a603c23f1c0890fc63f3c01f81b7000e0a7c00b801f01221d8c3ce81c5042e021410e8e7c8fc702240458fbd0fc63f741598fb502b60a7c0619423012a1d7c3b980e708b2576c804845f1fcd576eaea83fd07da1372ae7c1df01091f8e044808b1f7a0c540b0829f01261d8c3f18345072e404a94ad29512f51f863f08760a84700f401f8fb505663f3a9c9c0fd00b649a61ec80a4a42f021c0ec8254940b0d2c95640e3942a28dc2618a04800f038c0438089000e04b4060499387fa0fb429684d681c7001c09680ed022e0ff41f68087011206b426b80e3242e3c3c4c99008a42f045c003812d07fa03b41f681ad09ae038c14f808704ca49a47368f8b00ae4e4c1598f49036e087401c81c5242e01fa9c9c08b010e3d5418a816511ba234c97fc3850d8149a608b8007025a0ff407683ed035a135c07181ab06020fd44c98ee9006e015c9c9807f044608748da90f329660acc15c86bf23761c3c4fb499382c623a44678a1506ba4a9c47a40e38116021c00f80891f7a3cd474f803700ae0994048875b0ebe1d9c3ac920b245201fc85190bf044621fc85d40078602022c044800701c63ef40cf80bf035a49a409a924b05ba0b8485c826504ee264c48584e91329038e0718117053e0224a11800706024bfc16e95cea5ff001c18092ff2b9d57660ad816320d94bfe071800701120b8413b95cd020e056c0b1906d04ca4bfc485817d20dd508ea118fb4ab9b099446952ff8a4e492a071d2ff010e022c79a8f25000e0c041fe83ed01c6057c7c5852d09b64b1c1ae921f1f2a4944ae6924b2b9f02fc09a55cd810e022c79a80891e1e3e34a5a817d071e241a071c08701163cd40448f0f000e038c29581a31f1a05f446240e3810e022c79a80891e1e001c18083fd07ea02fc0cf9269118a143407152ff810e022c79a8f2506025732003c3010116021c0038f251e6a4bfcae6c2bf1eaa195c18a815d0656237297fc0870116001c79a8f2507fa0fb497f815f1f1657340d684daab9b021c00383011f2a487c1ae897b035a4a7a97fc0870116001c79a8f2501863df414f81172b9a099497f8f8d2b9e57561ae88ceab9f0fb40439315035a3e2c474851f1f29038e0be8f8c800f0a7c08b95cd0116573c81490ab007a105caea808f0eb61d7c3b3877301c6001cac155d78e0e1832aeac301011605a40b390b7211e06b404583fd07da136c34a835d21821afcae8d29f12f5573e14f81172b9a508c82f84172b9e57443b1875b0e9a1d9c13295d3ab0602a4004813b0489574604880412091573e049829f022e5734a11875b0eba202c3b387630e9a417c20b93e504ca560c82a88cf263200247479221048a41d418a94d3207e41dc946835706ba27dc28b843ca5f70ff41f6852925f55736045808701123ed47878fbd284700f4061815b2846038aae5c8f911da19dc47088fd11ba0dac95c55c982be3cd250ad5c9097e130450a55c991ca12f447e55c7874e0ea4aa755c586124ac2ae1c21104fd5706054948b051556fe28b8510ab7b0a24178828aab7705b404955b9836e4882adbc7050ce156c625284272b6156d628f957e818b0874144405b818a03f40a3405980b2016aad9c071006556c62938510ab574eec13695aaaa7f1084a9f55af84ca56b6ac195aba9160a22ad2c0512b4956a61328288ab4f0fe431955a5849a026a1a4c397069153562e894d4ab47085c92055a18ba206dc30d87af048d55f6038880d2afa21741f08616ab335664053559f870610d4393559d81924d9425992632b37505c23580f0ab331dbc42e861cab2f1cd430e47af8f5e217aacac4252b2701ac1df55918a6a16323c3c77101490f76136923d01250d263788348801f0f7400783df2b1a0c543c3958f8e9a092aac6c31502ca052aac5c0cd0312054a15dc2ff0575562615981eaab0f01c443f5585a46a024aac1c265014d56062b1855b0ce155fe40793acaafb10c4406880910ba200427984f102ee11dc05683c304be15c430f557b834e02b2abcc519082610f2abbc4150826456aa52c3e9294955d617782a6aae70a441ba87d2aae30c040768134aadf07f4ab5556d837a4ea2ab5c5310aed55a61ad870eaacf10dc0388587077d559620a843ca6cf022c25a832126cd558e2eb8407295e4e342005561911a1c5aaafc55f0816))) (q (q (ReplayFast.packedGroup 6 0x924151457b870a18c2279c029002e508492981f0868f001c1fe83ed0116021c00b80271f2642fc1a3815b02c2058c83a9123237203bc8a68041035a136c37387070272472a1a3c0892bc24042156c08b06aa4982124c7bf2bb5038e07189cc829705f448540e3935a0cfc4ef405ba4721e04124824507c200340a54007800e233c043805b01123c3c0458f3501c623f41568f5506ae23841a888dd06d615eca1088f8855b022c197831511ba1b041c295cc81c7001c043808b00b63cd497695d511ba0c547aa4007810e022c02d8f3501123c3c14f80e30dce001c1c983591eaa0c541a387df0ece48e4132934d2ba5001e00380e325da021c045805b1e6a0ab4197831512be1f8c953888c855b021c02d8f5506ba25ac4b192691f29001e07182ad09e6038c043808b00b63cd40038017004e05740b28f2528463e2a279d2ed010e022c02d8f351eaa0d744af813b120e481c7ca942125d50ab607180870116016c79a8007002e009c1ac92c71eaa03c40b284d31f15038e043808b00b63cd40448f0f07da038c3f19421055a059418a8f8b262a3e340be9271140a06a448942ad810e016c7aa80e301163cd41568a0506ae06a498942ad810e016c3f19421055a038c0458f3513f61f1c3f589ff02764c5c3898517010e022c79a80891e1e007c1fa81772a6e13fc93b86231f1a0f0c210849f09e63dbc41580630f0d1faea1089fb0f8e021c045805b1e6a273409d92708fc7021c02d8f94855b021c02d82ad1f291b3e35a86f7105221b2156c0870116016c79a942114c228144ba83571eaa0c544eb40e3810e022c02d8f3507fa0fb426d8f8b02be05940718f251eaa1a6c156805b010e1b3c7ca4719884650cc9db46cf8d7e1fb44fb43df88465662120c16102ce40a209cc0910ec60286289926c80b70904050805b28420f7c0b0813907fa0fb426d81a7036224b448a8929126215ee33a92b88273016c1ef816102b60904373857b0e3249b402d824107be0584a1084b901421f8c00388550a261d94a74809108420104883835d06b2241c4bd81a7253e04e22bdc69500b60f7c0b0815b284209040508007002e009c383857b224a40fc07884d3111a1b3c07f4719a842001c00b802722424734839835d0dfe03c44bd9539253d15ee38385fb224a241c4bd81a7034a4a5c4b543dfa842090405087e307fa0fb4045801f07ea15ec86081a7034a136c44692510dce49dc1c786d30e46188ca5a83c32146018c20e80a50ed2213493690bd25f6423c1cb826529e10906050805b01165084120857b216e43040d381a502da49c4847835d2ba10906a1080a100b605840b1911b23762404938835d120e25ec0d3929e827b112c2354139a5da0d744b588a312c6257c29182f306d647c41cc40a1a8421f8c38c817d00b605840ad8177000e0284aec903f20ee1fac83740a18fc6016c38c824102fa04f409c813b02c605840bb88cb22360acc879803f036e02443b1875b0e9a091412583df014124060d887ec9197001ca109107229e451c3f5c5291195090609e813902760e8c02080910ec61d6c3a687670142574c1ed82488143027c050874304821f3a38cc1770af71c64a10808b21821f8c00382650fd606cc2bd890106ba255c975838d2969240653089fb255e263496189a08af7022c02d8007010e005c00f8089211e05b41cb90b712c614b490b857a8fd7022c3f182652842430402d83fd07da0bf40d887ed211e0e7c0b6838306fe42dc07f8957254e136a38cd421011643043f180070e3209943f588cb83661fb61ab835925291fae28b852b2156105c21e880b10121d743b392888e33022c02d800707fa0fd4847816d216e14a40d985110d9f0bf495842818d9e1c5a07fca6514b9016e467805b0e321f8c46582ff03b208d410495cc80b7016c3f18007002e007c0448079010a233c90b832f2baa0d5c47e88e1112a231417980fd02461d3c3f694c704ca2404469828111e9016e38c81a701fe232c4748dcf1bc201e44678007112a0bcc90b832f2baa0d4447e88dd0d961cec1cc87eb0fce1dec3ea811d260a00f402d4de18e32232c0d3808707ea022446781d904b208e4a5980c09b9f0dac1b889010f8e2372446d42114591c663f18265042e1c6447a87e301124fbc446827b11a52236043888d0c6e233c1ab825a911b111431c928d11a6007c1fa86290c4a49441df917a8e33005c00f8007010e02242bdc085018103fe0d288e080b7016c0dc87e300b6233c9c98313072603fc0db83151b9e37840f282ab056a575435f95ca81ff016c14987e3012a1d6c3b387810012003490180ff02f64e4c179888f01121f2c3e487cd111a1ddc4228123037608fc18c93bb24161c642bd890111e2234c1c6821104ed4e4e04a875b0ece1e04004800d02960f64ac152698e761cf44bf897b0d2a5002901d269028d016e02d88ce9c831ddc0914dcd80be01843e540ff8f021d9c07f489384ca174e3ad87670ec61d34901405b800e1f8c04a805b06ae485c449405b8ba654f404a875b0f021d9c3b1874d0fc6001c045889511c20bcc7208351049e23748448dcf1b9a0c5c132824707b60f84ac1931900b64e4aaeed2110245390690b80070fc60254449ce4111254e4e0918061242139063ad87670ec61d3400b801f04ca0914123831507b64c640428eb89127) (ReplayFast.packedGroup 6 0x162c1e1560f837e14f2b06d5cb0ae20efab05c6f32c13172c2f256078e361b92b02c2670515580e41c884110a5580641f95f190d61ada3fdd5e50ff504c609895f0abff212c00195fda472519a2f3c5cd0bcd57ee0668032abf30a5c14d81f08eeb1dd407255f7809604a406380f0abeb08b411382e484c70984131874aabe71f243d08224abe30abca8155ef8252031c08a55ed8b9a4f1aaf5c85d2b971744ae555e9805a07aaaf3c27525f154062189500abcb144c90a55e3875a132aaf0c6ef0bc93b3ea9894e11d9d576e133861ca4cf173493341f5845207d2adfc5cb10162164ab295bf0c3957660668158abaf0f147b755bf8e2656fa933d5d72b99160e2c19266abaf4d549e355d5909a1ecaae9c0c92a0557462558154ab9b152c2f155cb84ce186aacdc3c522e945a68b483c707aa3b3a8b4d16907923b8aacccf83078e3db2ac7c04d04b15636a6383d32b130f4477655759006212aab7c3d11f1d556e255944080cb0224032804d264d50e60f4943881f3006407c5541852e0a6c0f9553d87d20fec30655018d561ab403883c2a9f3062c0aa52b98082058418a92b9012953c620a84111db153a628c851f1e01533635583c2a80b101ca0252c587ca4b12a64c49f0f9d531e8cb83d51db9526e77083d5234d513624b85d12899481614b829906cd366614e829902ad042e20a9074820f042c08395028fc34814a4d8d98868b02543f08344a93702dca4d54bb8192014c15980f6a937526c70c53fb896a4feaa4dc3d3016a353aa4cc75d28f5521e1f4947f87f6183aa3dc80b2af151ae407808ea867007401881eaa8470aac0f6541d87ca0fcc30742bd8d320af2a0cc6570cca15aaa00c6ad02220b929ecc6ab29314f3e203870726294e8e20f93a2a76b1a442b553af856607b294ec10d25394eae210947aa727014ca0c4931a59a24c2944c41725111c6613887188fdf1ce43f75373893e50723c2c15b0f094d7e17d94c8a69b0bb4a5d532380c651fa98bc4992b1913ce92284f2801f004400753138cee5502433c2d72a0101ce03993d8808b01149d54377851e219a140c37705014bfe2ce956ea5f719ecaba52ed85de5332429c59d10a5066e21a819b071a02b2975c4092b4924561ac8914a5d3042497b52df8bba4c8a538c6ad14e14b5e34592dea58b0fcc306424b8ba2092a961c4072bad4ae63b185d12b1d48369068084a56312ac26d520da61a171a902c041240a483404852ad86fe09fa94fc65b0d7d480e38392028e8f1d1c3b5529d8212121cacd5297824e03ba14ac04b025a4a72149c29505260104a4b94e2a52b4b5c3165273894a14a426b526980a656223fec0410ffa4eb290bc51f08794816148829328d5480e25584dca3eb0c740c68150a3e3157c0f751cd84da49026f0c30f0d7d373eac582e494cb10b42004a4f90121d9c40587a904ca292ea439582948f13442004a43836e151c8fa4a27880228261d4935e940b10a49b949ff8b9209b421187132b3127b6128860e93bf1a3435d49d58962526a052c42101491d5e027809a8eab1d543b387570f5250aa4dec2652409266624b944c83974f3c0e5498d885a10cc2c6496f8816026a4a5c0c902a1251e1d38075275d24c63938a6d07060d92490c685054923b6274812491bb1a6c076944a91970be4359486f869e4982414d26b10f90fd61ff83f501124b1413d47e984ca3eda3c3c101023d0e663ea87bc855b0364974811a849325bc465882913da237452382f5055a292c39c8399049227541b593b50112232c41489ed11ba291c1568a4b0e72021c1cc8259049227541b58787133209ec0e0867505ea1f0443789310d66290c4de862503b2252a3c3c1c105ea0a0c4a381d90f0e26f21ccc8dd148e20a44f682ad14961ce433a82f5119617843f48a4f0f8e275436583988fd319d436383998dea220c43786b4855b021c156839904b10ab615683998bf6290a156ca43105227b446e8a4711da076446582f5038226f449887bf0fd20ab44ea836b010e02241cc873d144e1114a7c864491db021c52185fb24e6096246ec82913da50840438029002e0224521897b128e07c412c88dd0d860b3c166827713bd23764a380890c6a09ec4ef482987fe0fb40438029002e23744148a4712020c2492b86bf0d1a23b412d82550c0e16f40f848ed9412292c4de83fd07da022c00b8027069a275447680f709ba130c070902b034a04ec490482991ba26f4465898d06b60d3452589d50d9606c44768a4b0cf60bbc1fe83ed0116021c51384db0e6e13047ce90c70dee056c4148882931b23740438029002e095495681f1036227549ab83831319237650282fd06ae27541cf838303622632465c32f119627b495688ed13aa0cdc46e48cb865e232c4de921713fe251a465c331119527fe043832f04b6290c2fd8a4b066a27543f689df85062662124c7c7149e0ab4525808704b60964197834d06a207044f689bd06e20ba4340824893af0e1413b49ada65e0a8a4d0c681054926365278a2707fa022c1fa81a511da2484288813b09d642e23f7c2f50cea0cd436583990fde1bd24bdc5bd24a524c633d82a2922b0bf4489c69505792406184921e91bb001c4de48cb867e27541568a4a911b19ecaad482b8d121aea414c7c105491fb604592fe8fd71b2c98247e3871a1c9a3c3c67b0493)) (q (ReplayFast.packedGroup 6 0x10c41df56c9ad9237ca9bec089086e4df48f356ef8cba19bc14b829d08d603dab76c00324415b8616b82cb04765b846c156eb8d7e1702b74c19725f15b9e14d829700a607c2b70c29b052e014412881eaad935b84b6456e5843a4902ad9c08905360a741d395b2adc302d4b7083d12dca366cb168e44adcb38e4a69969aadc7175c20394aea4630bb4aee4da7a91e48c46d356e1817235f2b6fc1b7043a5b7691082670f4e0a22b6dc80b10121d743b39288adb3099cb6c548b849e0d82142d48b05095b661328da0adaf015cac15395849e157c9ca56d584ca499ab69d1f92bd95b463b4884d24295b3e6ae821d1ba932a619f833519515b361f084ca8093021c02441c9836e010c0e4404980922dcab4dd69b1be55b2e6f996c987a635429e1c40728492dce14d829d074e4f0a5accb7306722d624b7c25312dd36662558d98a62f0a6414b93172d92336c1988cc0ad930a6414b8335067e328a98bc299052e32c4666833919e14ae6020809525721d6c0068781262d5b1e203940f0e021822a02c55d28095b16a5591f7a3ee5142b5ec3d32d795626ac48ec2ad87002ca7b432181920c840ab56c18dce4cb229cc5390b1d5afea308510ad7b0f5c8a456bb8ac24992a8fc55d2a3d222e4459268ad730f141e68ec291bb0c0446e55b7880e56da125c31504955ade0019466ad6b0c4cab556b382b642aab58c95d038625c2125c1b70495072615081c8ad5f00fc01e9032ad5b01347a456aba31646ac1e3916aa3170f141e8918aa76b0eac1f383f90c1a4ed43055599ab320f14b18c3d11ee9566eb1883d12b355aa60ad90909cbb396c72e82e4a5b3196c96c5021a04205840b6902aad4f070c87b55b78e0e4ac237fc6ff2b6d5a965b68b8d0e5e2e3a93ec65f24f95a8e19f8b30ad43203c048569f87e20f949d2934709b55a763fe8dacad370f14705569985660d7ab4bc467019603c2b4ac45f236d5a4e06884709d2b147c74a5691805a054ab47d3bb238153a6344870c9df753a477a851d1df51c463888152a70b0f641ed9384a6b7012cafb80f7053a0b92419c04102da20cc378935aad1b0fec26e562d8ba258b2266c6f10999430e29390c2ad1703240775689895a1452b43c707080e183a330c66108d55a16242850cad07508435f868b03e15a061c18630ac5b0104b16567f852e0a6c0f5567d8442071ab3dd21f0d7e1a3426e5641852e5902037c06f0b0559e61e883c507a63b5ab3bd67722de0f247735677878a0f4c76d567587aa3b9ab39c3c520a942b60b68161215959c63779608acdf3bac1e49172acdb3ba41e49170acd70f148bc5669a32a0f148b95667a3360f4c7785665a9c2598ea988ed0acc34654b2fc3d31dd5483e9078ef2acbb5974b2f83c71da1597e776965d87aa0f248ba5493a92617a2b2dc581278a54143169295091a199c39252bb86ca4aec1af565988421f3ab2bc6ed2c1159568e48ef329a645ea34cc6992895594e3d684caaca301ac1e04d599ab2355c172564fa85e12241e1564d8a5a100c26d564b82ce449a969d2d320f559262a5854321ed59161599644803700b400d80f6ac8f059c0b69080a75303249d45645ac3249a2992c6ef02ce4c92acdd59b2c63465c1e39162a9270104a49562fa326117c82f562d88465886138887990f20242ae9d3fb02b1531e7fe83c51fe1292e04887630eb61d343b38a4aa7d70f94286405b862a058402d93ea8c2f1a8435186169d9f0accae94999ac5a123230cc055077d09ae1359199016a09aca639621016a09ac1d18edd23364cfc2e587630eb6144c3dc885d0bca3b3c0388431077e0ef430c919514e253244cc90ab2c3e464a30cc5712c6a097c14586190e5e4672876d0ed29a6437aaf2c0910a961b26af2876284d758c42cb962100820e8c1e983c52c5e5914b2380b51de209ac775841500e210c41df85710d91591e02080910eba1d6c1d18435016a065c778826b25f21054a7b825f092a56fab22c0b5195d58be2cb80b52c5d590e18a805aac630f4c1e880b51dd94c8699092f8abd7152c90a52378b9648da1a7c37d069e1fc2ab5c4ab29f1545e0b486ed264953c604891f7289d352eaf5876297270eac0df80328e2f169c5c946c98b9602443b1875b0eba2174a7b880b0c2e138c21e44a18e2e545c291426b808202443ae880b0ec62174289875b1a9635241d194f11db210f42e594f728a2145c2f286c90a92150425d8ed309423b54271849b2742185c41c826b108255aa250c4950b96352c6a48435032e56fc288825f04d61c4cb1a8617004255acb0f88411d36128441c4811882a58c2224c11f10221122b20c2fd05c958fe2d9863ea98f3b3c038887f298d58860589620a993107ca645621ac423df2b1ec0cb08d558ee29484a510c158e633885610d7158de18a94d4ac6b10d40cb80acac4302c4b1056338b964daab18c5cb0c3558be77695871da158b622580f0a6bf03f49af44c78932117c0af84c6ac570abc079562984ce17440db93bcac4f15cc529562187a65882b12c7ff10b121c613a88708d730b940fa86b90b81588e41d854eac4302d4736561f8316498a46ec8dd057e1a5426c561d86fe0e7ab0dc37f04f120d637384d88f2f1e5c41a5619805a540ab0bc7b92c0958561c18726abc351bc40554ef8b9a57823fcd4ef0ff1584e370832aac23) (q (ReplayFast.packedGroup 6 0xea41f384db08e55df65c4977d173d57063728a08a597190c2af8640a0430e0c3924d2b8dba48ba684cf2f1ec6057c78f4c27809a4082610cc3522d234aa439c2652b81154e68f84bf1a11118e439886d10764b2c2a9864f08c5307e6108c1f098212f45894c219842309c25f8b1e983f307c58a579787fa0fdc01957958956129c0695021844e4082bc9d0b7205205a4ae45791af22058c0af8f2aaf233e740ad9080af1f0fb41ff860eab933c94ae48f8aaf1b0f9c1fc860ea8ff5074bc1947f0a214dc6133924089431b1c275837b09410c6e1ba831a8a474dc429146b191be239c48188eb11f619e4358576f91de092401955a7ab4e5dbc5ca55a7ab4e2c5c2cc8b18ab4f16842d38b90a6070fbcad346b18e621ac2140d30305015dce17c81fb04495dc639b872d174d5d2e88c8eb7079a4412444d7732ee11ac6358888905012e165c58b850b4e2c52692d74b1a495e2e2058606af1300249de4ebb8a32293a750cea11cde058475d4c1f983e130c613578786765aa2bc2c73723755e0e1f283e90a215e0679c911cae07449488e851d223134a618080e91a515c06b81970097531cc45d4577f97162e343958b8eac2301d4217961097432e843958ba2aefb1cdc5d04843908615d2414c4bd10521be2b54c73722493d6679d8f5902ca3e62810c1bd03dd3c761f383f709ad3c6e78d8f1d204205a4b544f1d9e363c72862c16102da4312b10c4230b965882893d0431eb205a4893568d87d65a32bbdd5892b1a44f2bbcd09b221605847b357778abe171abb5d76b221e4482bb5c6f10dde455261ad1692ed644c41e6913c986330d42cf85ab18615dd64a3858e97332e7c5cc8b1aaee7167c2d58b189a5f167c5b04c359a5e168c61a5771963a168c5cd574b8b365dc2968d74b14bd3c6ebb992d11e36059479352d182ba4b42bb9c167204134a615f865b01a530b6616859b0b5216946194c2d9a52167c2d18c2c9a5330a42d58d269a4b34942cf8d28aee31694697511b8a3e446abb7cb9b0b3a2c725b4cb5d16ca1cc45b4574b8b4e253a8f0d74b23c234a2bb6c4c30982281abb5d1691d912e0eacd8df696f70df41934b0b96162e0c5bd84ef171d2e0e27584e917052c2e57f8afd09ce2c2ab8dc12d2e355da62f8870eaecf18a413c57658bbe1002bb1c62525f15d8635d92450d12181a527c417149e10f2bafceb907a6441abaec27107bd5d6e0ec8912aeb30cdc06c8920aeaf1b6c390544d87465132baac45f29e95d4e31b94b0a467022421b9232a9430faca505721861259eaa2ec67b28ca51744364eafaea65c847575753843e087477b5751a1960c548414cf199820cc4678574f86121af2b3ec0392cf95d3632b86650ad95d261d39748ae975d2c615859918615d2e2d385a11a495d262128400ae8f59748a443b994e200cc1dc811309215d162d496a6944f0b6c16682348f3f560c14287690f321ea40e283310489071e0e3879f242917ae37d85eb0e02289aba1c193033257d28fdd40923f654fab91c5272d8b109c22356bd8d264992632c54b2d8909d613a91e68eaf102c12987568cd71a5c239866b24b9244e17f891298bf0a5c17f82e498bb10ac2234bbf81822ef6296844697772eec62e8bbd09de31925ddcc5f1776139c5df4c5f89d213ac62f4d35ad7a34d4b918cfaae8301ac0425725843a5c8611190f6ad7b1c4cb9256798e665c82ac4d6bd2b1101be114806ea85318e4a1445838452160a8b4d67922d11fbe1b587ee9103108c44054d18a525342b9ac55b2e695cfe059826aae1b0c24b86545f8192517ab84c6872e115abe02096aeac770664b1d55ef80ce57baa21c68d027913ee08884fa821b0434a214e2bad9238aaa9ac42f2a6950f6045943ca6b3011c9ac521985224862103d42f040d55f620f957ca8c70feca31573d8db61002b9dcc8d0fc63472287d1ef0a1d534625294d0ae7313a488e57378002000c4de540593aa422a2abc55728095cd60df85870a795cce3c98184ae630944305572fa52a09dab96c62d252a4e321f9c3f30c0d51b6211946c89f713ec9ef572b8db20cb2b94d42101dd5c9e2b985cb0836186ab83c629071a1c8a32ac6552e0e57d2b92cd352e4a5c8e3999722ae4b1cac67c57238e7234e2b90c72b0e6233c2b8fd1bb229e117c83b571d860a587295dc2cd07360e1495d571b80965672142c265050a560a190c4b506415c6621986450c5d5c5e18994d494970994525571584d60302532c4b101160e9c53257138ece48a2b88c18f24c5555607e95732aa95c3e15281710f1e1f12b86c5b70d794bee06c92faae170c2434586be8f470a8c3d18224ae130bb406f82a68cb316c435d86c30cb20b3c2c756038b6e491255bc6a30a62580a330c46d019204c404586552e0e493c02680690cc203b409482e52bea06f40f880330d2e2822330c46d0192493ca0b8ecf08d6113455b46558caa1982b83c66f0cba11aab82cba3173e1cc45c44f578a3a5c02796c053056607ca78ecf571e3a057c7965703ae0646ec28c919cae07146c28e9192ae03470c8ca851f236514f62ec853ca86b16fc94a830d285d13f60269435010913de27e84f708015bfe02681ef05fe57d403495faadfb058c04756fb82c20252b7cc453021a034a052c05701495bde34686beadeb0fac1f483832de70df437256f180e2) (ReplayFast.packedGroup 6 0x39840e38d89267e1d6c3b387630a265b642e693192a324f04210817719f9071e33182d50c760b6416b82cb1cba16b46e196cf1baa543c0e38dfe814f015c13681db014e0a2c10e8d56992f325c03b87a7016619741658cff1b42367469e863b1b3e172c05e8d65006e02443b185130bc614fc35f85c499ff02ccb6c8c9701661e9c67f8d5d1a8a02f469d4d45ac5a351267fcc9700ee02cc3d38cff0c76029c1458289043a39146abd3bb0ed21dbc3ae884d10ba4cfc6ab80bd1acd355e6ab85cb110235846c5937f1b85358639796089aaf397c6c3839700a24484126967e99ff015c0598e570c7a076c70196e12c5a37ea053c05705aa19a439182d705960b643d987b1109a1d9c9dd9519014e3974730817707b610849e08cfd9ca656c47274c97817e1e9a465c1fd0f45150e33a97730e561e9443b88ca853702cc7188e5b2c5a452a03bc7a70166355c16582d700ee08ecaca821705aa09fc32e854326020a6c620d6d9135326a42cd859f188217dc64b49a9987a32642fb85a51929150e05987a7042e01dc16582d70476355caca829b0a8637246de9237078e21546c987bb2a85150e6ff83c71c2d0a6e72b8d9d0a86384203bc0b3042e1e9c334865d05ae0b5416582d90b7216f431d87231c2a08c403b8e5d1cc2357414d839f0e16378c1cb86ef088a33fcb3c8cfc85370a6c4d48d8885370144126954080ef02cc3d38d570b7216f431d8e15052e01dc21283bf29ae015411882d50cd21c8c10b82cb03b634f42228d61073e0a6a6b0c24d1aca26a6b6c923d267d0a6e6d18d9f0cd219743858d8f072e1bbc98b8cff0e6233f20edc26d084656b203bc2170f4e18ec05985b90b7a38541188dbd088a172c16b82d504fe0b6403b86690e465b6410b82890f661d7442685e5017a0a6c0ed8d61191e26a44d59326991f1cac3968c8e9ac3362c99f8d6085370a6c14b81f31882310c01a872b0122362a70ac2d7059602fc11a4dc99b22150c6f24dbd9b3e150c70a4d578b66198a366c5fb0e5627f230bc51328a1071e2a581c686e310542e5884b1006185c42a87bb0ece09b4440922901520a2cade83712d8613b46e686cd2ac130ee02695f89807514c6a24a43872e0a2a3dac0632e251e9eb648e1a8d931e9c143454380c6107413695ac816702cc31b85e12d92150c36494271b9230ec7018e292d96290c29f967d01621e6cbd287b4948702cc31b96c90a861b24a138c3b1c0638a4165865d0d7a0b5c11d80b105ae0b54bd282771b7902ce36485431876197416b82cb1aae5b2c72a823b0d7a290c1118e151806197433685671caa38ac059822305ae0b5413b8d9f04ca36f660385a51815300e72f82d705aa0b2c14d829700a207acad9824d04ee367c132839f22420e5c6014d578d92150c61d82d7059608ec6de8e511aae38a40588d9d00ae105c9528e032b5d4a966e1853f1cb3485498795829ca336f43648c3b2a4a35341ea8dea9b7b02f42a14a4385ae0ec4165865d0d7a08ec33682d70b2219742b28c2c8d9302e42a1ca431b3630ec3648dbd1afa0994b648e290a863814031841d27ca56b43b492a50eba1ea471596b70121150e61d8a430d9236f46be96c905ae0b5413b8542931347e4a9345439c52099414c93311b9201345b9808b12ae26246dc83152232093c7158e310a8637aa6dec6c9187636f46bb8d3b07ae360a6dec6c9148630ec6de96c92d9638a4bd2931e9b7b1b245218c3b1b7a38a4bd2931f1a9936f661d8a431b7a355c6ce80371b4d36f661d8a4307ae34f46ac8e308d9302fc3644dbb812252ac0208dbc8d9318dc5218c3b0d92361c72a96cb2aba367a364cdbb0d9234ec69e8e31a42a212c42a876724721d94b9b80908d9338c43648d649c6338c46c186c98d924cfa718c22304ca4854aea82889b7739346dd8d5985ae0b5416582d91ab2150c6a24dbb9c62360c99f87630eb6144c2e68dba9c9b36742a18d909b771d9c2f286e71c6239649e08e4d080636646dd953f1ca24dd629393749c63150caae8d6a948730ecb6985e10c6e5b247188e29016a5b2cb648a431aed5e8e3d987a9278d290eb648299052e37ac52193891b920e4c1cb9119049e0d7a952d6c905360a5c10b821f1b92013495281eaada730ec05b80b504d654946f556d18b3e2922b65d6c91a9a18dc6ad4e03ae4a0b5c16a82cb05b2356410f8d409b870144afc4c3b98765b2c31c8e1a9b4f105c5254c3b8c6a18e47158c3b017202d402682312bf214fca698da72f4a09946c983c51b21369e6d38d771c0a36546f58041083a292a6d3cda71ae6364c6f285cd0082105c43c4da7878a3644b68920a987702e4a6986350c7230ec7018e2b016a369c3b1875b0e9a1d9c6cd93e51b86481613295ec9c0738ac6b98d671c0637646b24e0384d635aa6ecc2652da64f926d3c297053a52ac6d34c3ba9a630ea41ac763075e144c22c88350bd130ee715866d0cba15b4025803504b25e8cbd38dd9078a30ec6e14dd99c0636a42e6932d264a1b9c9028dd8987738ac16b82d504d60f142a582771b26099461d57a79c5637246f5826b24ce5e961328d94af4735dc6b983c51ad50446284838f02221c9433384929a070de407e87c88aa75e742a984c31a055e86280938caf3f18bc391579d9a365e6e3958d1c8e93336409d8bec875f01043a483aeaf33))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94a6e84e12e0e305c5568bf717662f345818bf30b4e070ca964aad95ca2c646078aad18520364bac80fd25152b9655f8c991a4e2b9464a8cd5172132661ba829119ca32645cd8aeb03f60cdc09d975901fa36cc9094ce58386169c66e952d1515337634f8375052203f4a968b3f03f631e6a3a92ec957f31e46628b51157e33560fd9254982f4dfc6538acd19c62d8460b8cd501fa19ec06c8a47023e1cdc3bc8ce50f7e1b4c95082a7038633729bfd1ef17ad4db617e8357073d4d1e06c868106865c3a108c62d042218c285ec6ed0a3e42f299dc5d70c6a18b298cc46708d24db2915d3bb04da108ca2b4a4b84ca292c2aac5cd0006000491545518aa2191c2aa51f9850220b262dc3391641315e62b8c5aa193105cb5050bda6765a827e0cd191a361ce46764d219a42056c7e08e9ea11f06b40424fc1a3f25acc8fc815b007a423c98c826b217a43241e88da71f8143260ad908f263247e413590bd07a2432285ec03d217a02441e287630a2621748608fbd2146105ca6996a1217e58243968880a64f1474ab2531982b6426291ec4132479423e0b3815b211e395298bc635296d4a9622c89a8a11f423c01e93cf2172104c860923d8a3a5a8291bc5711a9547fe42c93a2a3f3056c69090b7817e3a7a690c15b216e348405b8fbc9a433484b5950b79a42056c85b90aaa3ef521c26d50b782b600f472a84030a5a015c84c809107aa1d6c85d87672452281485f4e6188062efa72fc21d1cbb09949204e5b8d5a1aac1dd4e578c761094a584d23812247fc914480f901e52aa690c15b07a64262679cd211a461ce46794e5582b605a485b4c75a0da058c8144c73a0be0f4483894d32ce531c607082a498b317bc2ff840098af31c462c872b18ad31c6399872f18e1316e63a8c5b0e7231ca2abc4a707fa0fc42ab4e5385fa0c140f84e5182821f3a727d42d24c139361278f2c9c63580442b4e2b8d2611aa70bc3f907ee1b945008a090e561a3c4fc40a784a2577c8f780a713f1385637e87031411384631b860c9c075e8c1444de58d2a0afa6f1c6d5268d375616d82cd0475374e57983251645048606f828f02020bec34f81fb05921f4c3e4874f10ee1ef409092ed04425c226e4c375260a06143ca87da9b8709c4a2c4dbd84ca4cc26ddc7a92b71368e2288501096d3686365831a9b3f0c1410482349b3b109c22184009b27032c6c94d9b89060f0a6c9c0530566119c07b4d8f884e12b42004d8d88a256025d3cd8d174e1cd45c54d8d8e661cf45c74d8b884209b438a861e9b1301d42c583be9b0f18dc3184d7384ce56826a5cd4b0121173e2e7857686e309b442588550a260dc440187bb101a22041458d678e6a55926b2c5cd27153586b7680909abb1bf43384d5b851e0dbc9098d4089431cb42504449820214bc25c8448948f036408f92b311191196260834301c2119226ac4d5148d1b3e17d86750d9d356617a86791aaf4d3494392f49a8b0e0c9c64d418d020cfc1514d3d8d1a3782698d709250e0b1267fc4af0a15325e1ac839e988301f408d43038d1e0c0a61ec6770d6d044e089951c8243040409048138d0a070c9d382248cff112ca4244658cfe0a943e287511026221c232864d0ded30eebab92cd0c1930de20a9216981300640a94c078b2e184c38a92cd1a62167c2d18d37260230da601c417082a3c5a4d4c53f075d21ee32e866f0cdb134c23546638b96108c40340499aee012470245738ae220422b3c4f527bd15162019722853710d429481972695071e9db91f9277502ce43d933e80ef01dc05b87a6814f1cac500407785ae0b54059827f0cba0b2c16c80a7192e165cb6c81c700ee198c72e4077838e02cc3d38077014e325c14d959513525b6416b82d504fe15142b38d732c5a37922b3c5970cba0b2c2b98c09187a38fc2fb86bd192a169c64c45458f4e02ec14d41c781661e9c03b80a7192e0a6caca89a92db2151405d85e10b2e19b432e8567246e15946f28c3b0ae6071a2b3c84b10aa200cb8987652e4e00040488d728a8b0b5c16a827f0a8a30ec29f80bb1c6236222a2c5e10b2e19b432e85671baa087c2a28c0693531e9c053829b2b2a325c03b82d705aa02cc13f8d932db202cc6d08573181230f410f8d8d187614fc2fb8d9f2e4e516c42c429b814e325c2cb82d705aa02cc13f865d05960a6c4d48c031b3d26a614d80a7192e165c16b82d5016609fc32e82cb05b226a4111805703b63974601c6bd188126a614d80a7192e165c16b82d5016609fc32e82cb1aba356c13686638d7a26a214dc0a7192e165c059829b0cc6300c6ae8d591a7633f62e585e3109621543b38765245200040484c038446015c0ed8d892db24c7a331cda11a7a39346b291f7267d0a6e0538c970b2e02cc2f0807705ae0b5413f866d0cba0a6c2b28dc28537165c0598e030536198c2a28dd52a46076a331c0b30bc2165c32e866d0ace380cb6c8c06853734f41ea8d90814f366c3d380b305ae19b42ca86630c7616b42b88077014e012461d81c71cb609946e984232b41071e05981c71b1237546ff854b0535071e13684230b96186c42c875d109a36ec6b394531ad5029e3d380b30cc618ec2d6857100ee029c6ae8d5b04da108c2e5861b1a8a216469d884d1b86300c6a040a785aa19a405987a70cc61c8c31d807705ae0b2c16c80a71cba) (ReplayFast.packedGroup 6 0x7f407e84c1068626843de87c51a061d3c3c7828b023605d43d9807b2825048612b80970da61b6c36e838326da4b5495f81ab034a47bc1cf82e70362571409085e92c2a189c402840109b628d455697008bd31b740aa86d30db61b14270871b0bd2593405e8d9d005e007447d80ef1e3517a635181550c82190c2f085f70bfa165c26d85e9163a2c1c5ca8b55151e07f40e185310d0a2abc41e854e8bd324942f48bed0e922b8455ec0fd1b91249619d8337199517a68929119157a147c09d8bf5179e2a8c5fe86852eb2543437c412187064b549b692bf073e0b3c04b86650dba1b6c54c86670356069416881b12b8a0484b0a85e9088624922f4c5e9087e190432185f70b892af689291190a3e4242558c1fd04062c32557c0fd2ae517a62868401074e4d3a090c6d30db61b7432b86670c52189c402871b08022b4c26d802f003a124c07797990bd22ab4b8089bb123e22cc4cb8a1b140e0dd40904aad8c6e2aa605e825a8bd3254c4a28c1f2f09095e1c192d526da4afc1cf82cf012e199436e86db15321b4c0d581a523de0b9c0d895c504ae305c2f48627100a2abc20045e987064db4ae292d5036206ac0d2839f05ce4afc8f782cf012e199436e86db1532305c12b86d32c2a138455485fd1562190c2cb8aad0802141c21a827f157e17a455e8b9b15d6343406c8648957f2f3455f8c0e957b17a48928abd15ba1cdc5764abd8bd22af439b8bcb17392af65f48c23191633545c34ab19b3a2abe6168aad91e6295452c88b713820cec5e54aa98b8a18f254cc623298216541d3842d08023674492c5fd0c81095e1c1936d25aa06ac0d291ef073e0b9c16781b12b8a095c60b86230b5a4f9a12bc5f7012e1b4c36d86dd07064db496a92bf035606948f7839f05ce0b3c0d895c504ae585431e86410b2e16b405b80bd1b3a09fc12e8a55124a253445b89c10382337212bc1550c46201494184db11e6295452c833b1551025e1c1936d25aa06ac0d291ef073e0b9c0d895c507261c94b83872309c253743118805012e305c556853f0bee4a8498a82571532345c6628b9b15d62fdc69984c10bd21a0409d80d92e1d2a6654c8aa906760ce45a84aa9a24a4484376873721222fa409d8b8695332e745fc8c9b19aa2bb22f4c33706722e7212bcc23181e30cc57285e8812f0e0c9b692d5257e06ac0d291ef2e0e1c8c4028725073e0b9c0d895c50d46025c12b92a115322eb45548c19181a30042cf87b784061eda54cc6a303fa193c54c8cab159e320c03e828f01fa0de4aee4a9983fa1a8c2d08a99156a32b403e80fd0cea2a7e95a86b695331edc5648a7f15132af456847b7851e03f4976873f10d603646818b348e7f4bb4959811e8c9f2f1c5ec8af915322f6c2d083431795095e309864f04ae2f1c5ec8bd515f22a6442981c310821efc97d425784ae07f435186130e7e33846558acf1906214c14780fd15111cfe309873f194a214c33b96008e7f184c147873f0f6d2a261bc93e08f6f07f4351861315962ac4455885306f24a0c42485010fa6040c563473f851e07f435192ed10d620fc681885318fd193e3518bad1552306460a8c0d180219ec2cc828f0406340caf842578b421674670409787064db496a92bf035606948f797070e46201431086230c261c94a6e84e1073e0b9c16881b12b8a1aa4389807707262a7c39f80970c6a17ec2fb931504ae282494185011a56193cb0787951d5d095e39291ef0e4620142fd93150bee18d431b8613153e188c270869d15ce095c3cac0b904a9095e31a86230c263abc32797a104ad193e0fe87b70c9e569c2d08d2d09823442327c37505221a8c5578a8901fa1f4c1648849103a1e542ba81850c9e04ec23e8b7c95cf1a742198ae70a0213f461683bb18692b9e219850d04af509497b409787261c4c1c1936d2b8a4b540d881ab073e0b9cb8387230e4a138495f81a523de53743118613153e1cfc40286a900ee096c12b80bd012e4d24322956925be2b9c9418031141215847294ae78b2e07040fe837505221a8c27086a90a0234ac3db86730ac22abc54480fd0f921ef415382a301b22d7a544cae915122b6c5738abd8e6e0d0c8924aaf957a2a9e1ba82910d4603f43e982c9109220743ca8575030a193c09d847d16951ede0fe86a310a62124ab980fd02061edc55c4805813217f412d47b790a620fc43588410f7e16740e1868505460cdc9768a8e8e7f0dd414886a30f6e1cfc4028b1d18162abc10180fd24265d62402c53f06ea0a443518599100a29dc58680fd040631e2402c3370276171484947b7961e2a9c6088af117fd1cfe5729125051a1edc5848805163a3094557873f027613049a34b098bd22c545558c0515e3080c92a4ae5866e0ce458f92a1162d17a68928737051a1ecc42685e9224217ec2fb8c2e953f2a7c5788bb717562ebc5498337224a2f2c39b859917724a845d84a9f95ca2ecc54f8bed15462fd458380d90bee4a8419b8bfd09822c244d04a9f8cf6168454f8aff17ce2a7419b85f725420364892912117de0a943768b098f8a1e3c0ba808d04b52a7e54f8b0125422c2466f96a8953f0cdc892873717962a7c9508aa4979719ec06c929b25d92ece5e78bc917962bdc950978717a12b962ce8853108220fc3df886b15ca30f45e74ae58d0a070c151833725da2c1a556c7230c46)) (q (ReplayFast.packedGroup 6 0x28e407e856f0f1a1e4c3ec81710306061418d8421092e1b441f1456f85da1f0415297590cf6344cb018d1e8553046c09d838303564db403d826301e603540d8832f1b421f643e0856f15761a044d082a905de2014570456f8f82046c365837507064db403d80d5065e0e740d8829101fa372427090212982585432b8629073232ec63b8203188e1afc65f439985da2682131c1b1023601ec1ad832f07064db41318741106215bc65a8d0505da03643408da107320a92418c11b0e8204ec1c1936d00f60cbc1a6835b034a05040aa81b103562b8c3658da10fb61e3c44885fd1062348481881710dda40ba418c09902e620c443a489191620e0c94194bf2c2a1b6c27084011b92141c0818ad690eb02642fe8f3c900b1a34b86930715b6070c555456f82361d0409d838326da01ec197834d06b606940a08155036203f4402856f10ea2244b0a872309c21b146e448918c521884313840126fa26541328faa90eb110c04c85fd081915be1c1936d00f60cbc1ad811b036206941a681550e82201407e813b01b233043658dc909c215bc81048318dda3d02402c13b0972593426d80990bfa19044028d2101b205cc66087890faa3682402d02318e65c523a0c26307064db403d832f06b6046c0d281b1052206ac48e8a9d17922fbc5ef82ed01b226843de883f08ca2f0c1b9846d2c9a136c04c85fd04b2190432286130c46165c5f486a304061f2442b810117ce5aec5f0446587064db403d832f069a0d6c08d81a502821d02131c38326da01ec197834d06b6046c0d2814102aa0e740d881ab0e260e4c22c84d908ca247454e8bc917de036c17686870d96130c4d087bf0ea2221c37c826317861d06b8386db0d9d098e6d882910d5201dc12f826727a6098c83f8fb701f6189ca1b80ac88cb0a4409d846515762b8c07084c32055119606d902b206236942618cc10e820bb43438891054a1eec3de828d08ca0a2a0a0c15503620e0c0d58393005e00741f380ef09b62014b0a87230cae1b14bcc81411166247c4758a3b140e036c09d976d2055050627083e709b6007401780ef07420554441887504be23cc25f88a9125e227c488868101b60bb44d0907f20561f143a88141051620c444387b10a4253dc37c48a9897e4af409d88a901b640aa479c919115e223609d8abc90eb0f9c26d801d005e03bc01281552c6a223443a8918910722649b188db11fe239c176934d01be4a1c4d0480587ce136c00e802f01de00940aa82910c26188c31491e7100a220c44688f311324d8c46d88d70d46080c1ba80fd05da48449a6488d897e2234486c0e101b622a2446d02b1f6e04ec132890c9107201400e802f01de220c49788c9113e24643659799012e1a344954883803a00bc077887511e6226446d88d711ce1a8c10182ed2f322abc3468697109223eca6c88ee90eb0f9c26d801d005e03bc09d88751106230445384c104ca3efa441c0d9139226d43659799012e1a344e34875a0563eac2608265134d201614888b31456247c4dd88eb1476265c07e86a304060dd417680d90f6f484c4d047499fca452c8948dd921a5193e7f38a4f2295148e84c90a3078a42aa12bd4c71fcd084e46688db038623ba090c68503861e8a08dc1a500f60d6c1a6832f07064db409082570a4632ac4ee8bd916ca33a44ed828f05da03f406c89a10f7a1f143a7811b00f2193c33286dd0db61b3c64185e919c6188ca608a991b3a084c320963504a60302367c6292c2a367432085fd287e09ea327d7070e46320c3118ce30bd31a8c2f4452384ae0e0c0d5807b06b60d34197936d0362148c35a86730cae1a3434597070e46136407986130d9e193c5a28cad1946328426086f781b641b2327c07b069a0cbc32786f70e921ef43e2883f0e9e215c101934d18f51d2617682a525ea03645ad46f78b2e495a327c2ed051e1a8c6688c7f25ea080c32746cf8d1a13645e38bd315f22f6c26080d920d91ad618486be8a470c241c186bf0ce6195c34687230c46329c5eb8cd305da355a12bc07b069a0e0c0d5936d02422b3c1ad81b104ae2b4453f8ac909822ad426c80f3158a0384836425786125bda090c383035601ec1ad834d26da095c39297070e46138431181b102422ad453f8ad1159a2b2439b84c10b3e148ca3241218d3e0cbc17d81211a5e2d145b08af90f6e2cd2090c2fb024203f45e38bd70b3e2f2a090c2fb024232b465186750e6e130429186b48d6751d435945e98406340a232c1fb1a05095e03d834d07064db412b82ef05f62ad212bc1b100f60cbc1a6835b07064db42328ca316ba2f4c12b8ac888cb1b1432b8667065e11945a28b6714fe1cdc367888d097212f44368b5b0f7e268406a847288cb1b1432b86670bd22ad4568867b0e6e130423286f7158a220c3e089a101aa11c2327cd030f7917a604b8bdb195a095e07e81218cf64b8a04bc73709821b3a03dc38326da0e4c1cf95c525aa06c40d581a5059e0b9c8f780970dba1b4c0aa8257024201ec32785e919462d746098ac901b2168407e873e8bd31a8c2f48b4516ce29fc588828f0cf61cdc0fe85a10d6621ac6819767166917a62f48a891569193e3278bac8bd303f42f48c0d195a168433a87370d6e449443a874f023e057486045e981b2291c39f87370b42306a03dc6a319562b3c60c8cd917b22d94674828f01b2) (q (ReplayFast.packedGroup 6 0x2fc05c82630c86191431185fd09b64a0c013801701de495c325813b055a130432c8a57134a080c32346598a36146485a464b925224b444d86cb012d191e09d82ad098229a492a88be855b40ac6908f3684c702e403d80bf024a047408d81a5036206ac1314173827613046d0970f0fb634843c7817284c70e0c9b6832f06b60e7415682628c431e3c2c1c1711a4205ca2b7ca97012e2f42131c34d02aa0e741ad838326da098c2fe863509b61c8c92780f3081b57246908c7484c71aa403b80690c82189ca6986d104c60b942c1825884c71034333871b2e02122c26c95ef04c5103635487252d0a19c2156c59700f21aa432d86730cae1c9439184e10c26188c313863529a61434ac7934f01f60ab4206856f07c60bec54f43e3952e0f8c561456f99960f8c5e7440d80ee25eca7d42ad881a0bb4156440d881a15bc1b9826f04060bbc175862102760bdc0c2864b10861e4a310caa312f62a4a2b7ca9507c62aca283c6cb1b9110365768aa107c71b2c17bc13b1b9109be1b982910d46080c3e483e2824b04741c1936d00f60cbc1a6835b023606940a0839d03620a440d586a900ee049431186290c42189c04c826f0cb619cc32b87250a1a0bdc0368507112a2a4453d8a8b1b3a4a0c1b986a3040603042fe97190b2e1034a698a8f269e0bbc39b80fb0d65141e03b86a90c52189c036867301321884311829105da141c32380c10c6e367446988c50ade23c2323c6210c52188c1488079017e5c642fe928311a62314478857581fa14f62f48e408a0f0bb403b86a90c52189c036850d0ce6196c04c86230c260a442cb8639081a030403c94d3269e03ec54f8b9b16822c1c35182030bd22abc3bb8849269a215c5bc8697172901b603680ac881b18e431a80990d1a1364367840d25050bde33986210c52188c3098af714fa2ccc46c8b510406367494186a30bfa5c642cb82a5155e09844248b5510ae16dc5a742a585f60bdc5aa897b161d09be1c1936d00f60cbc1a6835b023606940a08125013218a43118613036206ac13790210d8a141c29e9283088619142cb82a515ee29f45998b510aea0bec17b8b55260e2c3a2bac6a304062abc424857510ae191c5a782612e1a2d52152c6450b2e18a431181a5023606ac03d835b065e0a9432c8b03167e2a2c176826117365c349838b91163207ec03e812084c30a4434f86b710d60984681465980f60d6c15286452042199c31486230c26069408d81ab065e4cbc2cb82910cb229ec53a8373040619ac17782eb151e4c1c53b466b8d460a8c3de883f0f9215e407d81030762124c54246598b2e0bb415187bd0f7e20fc43686b70cb2080c2f48857160e5c3458046598b2e2d04b8693070cb114f60d2811b05220e0c0d5807b06b60cbc9b6889511b2234c46288f104b20bb415281c10bd21f72283c6230bc217dc2fe863525065d3c46c88fd11e223e496782490b325172137c38326da01ec197834d06b6046c0d28141024a026431386210c52188c0d881ab0d5201dc38d850d04de112c33885070bee17f429e80292505141e28382588133021c04c92828a0f4b7cb07971903ce59346ce866b004e03ba137c1a50362049431086290c4604741c1936d00f60cbc1a6835b023605040d584d901e609bc28386390d9e4a0c04c840c8da34b7c12c46cf810e225446c88c511ca096407e81c11a61141e26c974f2e32367447292cf2e3d09be26c86230bee17f431a92832e9e09244788a1511f24b3c2cc91d4824b04741c1936d00f60cbc1a6835b023606940a081ab2c2a1c8c27086670cae1b1436d826f112a2a4453e8a751b3a1a0432085e10bfa4f3c2008507150a11ac0928a8284df0e0c39186db0d8a195c333961509c204749b6807b065e0d341ad811b034a05041378af716ae23646ce86410bc217dc2fe93cf169e100433e8507169604942358b48824b20a4092426f87064db403d832f069a0d6c08d81a50282585439186670cae1b6c36786d1054a09ba368c4e1065e2ccc4698d9d0c8217f49e784010a0e2ce432480d501be11cc59b46cf87064db403d832f069a0d6c08d81a502824abc367465985da2cf45868b3f038601f446542a58d0a1a0433d8b972e1a2e92137c3830e461b6c32b86672c2a13849b6807b065e0d341ad811b034a05040d5826f004e005c46280ef01fa19643bb82a48cb30dcc3c882a984ca061a152d34d04c62392137c2ed09c20cbc6ce86410c8617f412993cf0802141c21a80c100f209bc09194db02022bf2137c59705da1ddc3bc877f0f7e21dc97a82a525da03542398b7915f616c40c1c0fd06e60a443c885e9030e2dfc13786a51a0504761c1936d00f60cbc1a6835b023606940a0839d036206ac08e88e9150e2bfc5c68b4d08ca0bb43408b3b0306035406f82a916e915be2f483e38f7a26b2154cb3b11d25bdc5c5869f04c61c9439194bf0c46188422185fd170e5c6410185972aa9098e333865708e1060e176837501fa0a441cc87bd0f7e1e442f48b870c46530432c84e11716061c34f826f0e95047603d839d036206941c181ab06b60cbc9b686a900ee098c06a80f303062a745e48bef05da0e643e2874f0f0e2f84225811f01f60b94246934f0a0e01d41df91eb023a01f45d74183870606ac9b6807b04c603cc22c80d50362046c1ad832f06ea04ec1548ae31982) (ReplayFast.packedGroup 6 0x2646a2850109c2004c06a805900da2bf453a864915ed01b603d80991a8a14041c186dd0e46188c02c86b303564db400980f301aa5c1c270839d02360a441ad832f06ea01b45488a7d14f62a2c542826f0406040c3db406d80da025c599809f05f65bdc5aa409f81fa060c431409785da0e643de81830c922ce2036cb570c922e0202cc38303564db403d801301e6035404c8d4509c20d6c280839d0362069408d832f00b201b41ba813b01fa0bdc0c2864d0d961e4c3bd881908fa047c1768cb880db3514270850107064db40368bd10c922f92036c0770706351436e87230c465c1c270936d0d9601b406e856f2dee2f3a036c6cb1a8a1384280829105da027c1cc83730f7a01b45f48be10d46080c08087c880db0e643a888870f8a1e3c34083830dba1c8c6a284e10a021aa432484c1012e05d437c8be3011a178434682591a564b7cba74059870606ac9b6807b002603cc06a80990dba1c8c31197071a8a138428081b1034a046c148835b065e050c036811d153a227454a8aa5154213041b986a3028204fc0a389a10f7a1f1402c878f02ea08fc01b9497267d051e17782eb15464c2454941418fd605c43c787da823b004c06a80991a8a1384280811b035601ec1ad832f06ea04ec08e808d02de1e243ea87911b4206140818ad8823b046c09d806d070601ec03b86a9073a02641f88d450a021b7439186230cb212c41c982010c7204740a09389214905061e790ba823b0504798406d80ee1aa41c1807b073a02641f88d450a021b7439186230cb20694b83806d0962046c08e813b028e42dc100c01300ee1aa41c1807b073a02641f88d450a021b7439186230cb20694b83806d096206ac9b683932a22030407780692bde00b41728215042e42ac7de90a30822018c142414784a6093405c80bd1d4a3a6c74b843f1d39047603d81a506b606c40d58a9d154a13041c181ab034a02646a2850115361b743918623154201dc354807b073a0fc432c835b07d24c541d99170802701ec04c8d4506b60fa498a84b1023a01e405c840d0025050e55c8a9702060f8a06ecbc9198204ec07e8506813f19245e040138706026436e87230c465c1c6a284e10a02069408d8291035601ec1ad832f26da1acc0098b3314f62bd45a188d5167e2ce417680fd06ea1b2c6e4864929b6050c06e87770f2249ac3e481870902080410287472415004e1c180990dba1c8c3118d4509c214040d2811b03564db40098b0316a22a2c176818304c1004e08d837300f602646a2850107061b7439186230d6613840d881a5052206ac1ad832f26da080c0a38243150e2a4453e8897150a1a04081826f0f921d2c3e582c90f7a1f5c3c9881b13420a8c0c388ed036e010c04f87eb02861dd4009426f870606ac9b68a7d05de1b44323424384860a942ba42618eee536a121c0fd05da14f20a3cafd14ea2bdc0809230823b047403b86a9070601ec1ce809907e2351428086dd0e46188c32c8613034a5c1c03684e106b60fa498a84b1092a0fec08d829103560cbc9b683930182094c126971904de090c18b826115fa29d45818af7118e2bd4080820305da08fc3248263018603741da9455028d098618b86b30b2e1b3c1548b51173a2a2c1768681030609843de8b9b054616dc2de8b9103862c62154c5970522080c1548a7d150a040c36887d310920ecc2bc46d185de0bac54785bd14ed0aa6101859705520a9455342a981fa080c14882ed05511b3e3598b3314f62cfc59c82ed01fa1b3c5578849103a52a2367c1f7046a2ac2359c6a30d4a2dfa121c13b04861acc0af903720ce3ecc6ec90528d673ffc9e991a0848704ec36782430da23be487e86b320311b4620883a528de0f343b493e51cfd090e20883a502be090c1e68e950879090e405880d0ffe1ee4121828a8d9f1b3c20b88728d9f3ec40af8ff28cb350bc1e1426f84de196474d90851f721ace10e866b80ae105cad746598cb20f3474b4659882210fc7528fc300ba110e10e95ae887f37641e68e7484df421c85890a11bb23eea08ec38301321b743918623034a01ec1ce97071a8a13841ad83e9262a12c428083f1023606ac197936d072602f405f86390c6e0eec08e840d088610fc32c826f15160ecc542465996a20ecc5a5443f967e0ecc59c426f85da03f421f826f05da03f41ba82910d4a0aa63e587930551110e1ba8291088629f453d8a85087e040c13182ef0c8f495c547444386ea0a4407e844316662d2c21f826305f6495c5aa444385da03f41ba829108862cfc59c826303ee08ec558444385da03f41ba8291087e098c137cb8116fe1a0413742638d4a098a21fc1f7040607ec11d8b18823b0a4408e8afd14ea2c0c57b8af50d4a040410182ed06e60ecc131c2c91036120208ec11d04c610fc0b18e9f271240b221fce631e420f3c79442639a42057c7988e6502830f3c79d411d823a34847378f71079e3e6208ed07b1d220f3c82b409981324abc232409980f60e0c9b6832f069a0d6c08d81a502820264092811d073a06ac131806d0182110c21f864b2c9a189c323890f125a242c44d80d909821fa2325d73d297d189e013801701dd01b61c186a900ee01b4313959e8133094c05e80990c81191e09281a500f60d340aa811b02765e4a131c125023a0e0c9b6807b065e0d341ad811b034a05040aa81b10356)))) (q (q (ReplayFast.packedGroup 6 0x99c16347f9830a263a3c9c79312a51fce1d58031003a18443f5c68b0ad51fa61d383ab0b1a379c6fe96271c0116862d0894e8fbb0fe41f392dd0d7a1a2c30347cb8596197435e478d8f1a29623dbc97d0b3e25ca3dac97d12e6168449b4793927e1ce44a8478d94aa1ce44f8478994ce297c39989f48f0f298c52f873913e91dfe5188a630e6e297a3bcd5311d851dd618a90988e8f299c3998a5e8e83299c3978a628db7107452546d187f20f9c70a8e108d9f1c6cac046b3a7ea54a232cc9cf11c6140419b975b136519263248f028c9b0fdc01788e30686393c4fe46498446087c75a4647a89227922f7c965066a26022f2c965066225722d4c3f907de15e635582df05c61aa4999457587f20f9c2af97308a9f15d42a7914f078a46722bac3a722f515be34d84708a9f0e9c05f920f229d14f61fb83a908da11c4349964c8a0f01049e880908a03238c4e7833b13f910d621a8089095e5d920f1c12900e5074e0e981e3006513de03583bc89ab3ccc791815f1efd13465ac8331067e2d9a266cb212d462c92260c08b09564f0a248c18f29b911f62eb84291b0d10fe28f84cc885703ccb1e80ee8783014c159824f11150c5e0c495d8854b1234532934e84c31084b6b4243a0d6146c83141e1a102147483c419b9caa4bc4825405183c2007400b80150ab6157c2f785ff0be60c5c23e805103360b2c16b92dd18622634942840109ea0ef20cdc5f303c211f4028855f0bde17fc1e084f680a311f4029804d00a214040cd83d5078e34fc1218e8a833711f4029804d1d1236a41e782432089014623e804d00a210ac0cd82611cce35ac1e782431eb9098623e804d00a20f541e38d3b048639a20cdc42b08fa0a940cd804d0ab6157c2f785f30a7e10fc1ea83c704c2090c76a86910982163476d8c071db110fe215847d033601342ad855f0bde1a442f984910982163421f83cf1d9a3b1c6038eca887f10fc8974491862e145c1528035002e17bc2ff86e704865d246fc849509a110fe34884c10b1a44d460391328857124423e83170a2e0a94029804d00a200d42af86e70a7e10ac28384d507aa10fc76f45079cd60f547af4501862e0a9429744d5a272411c26a913a89ef5d8461844c188520844942862c89230c5c152843b0a5d11f623e831700a6014400e80170abe17bc2ff86e70a7e124426084f71b0636147c18d8f084e1b54ac044f78a2e14ac832913d02d2117c3fc804489830a942af91b489230c5c152805300a200d42af86e70a7e12448da4243802e00542f785ff2e92109412144918a2e12442609159209a135624b84d182d24f5a260c7fd20e112467cc8f291ece3e7c24b845788be20840224317854a014c02680510abe17fc2f9853f062e124422b443f82d2117c24b843e88af115c2608f991e523d9c7c1804518ba111c3f98f15084a10a43b38f7523b63e92260c4c118ba111c212842909a2454c1e4917e89a31344826915d1fda44c49d687b50eb513463fe82c88983467c83287fd2279124618b847d854a014c02680510abe14fc22b83d32291115e77b8e731d921ff4749443fa9d60112215d49b22750c5e2af85ef0bfe17ccbb0831687c758bc89b4317809a07842af85ff0be60c5a1e0c6ab003a005c2ad855f0bde17fc4c684010daa0b1625695808487090c1de42bb895e5602152c04d03c2157c2ff85f3058a0a9415d831798620c5c1dbd589076b563489b4317888e1094214959085770b14026855b0abe17bc2ff86910be60c5c35582bb076e007400b8401088e0ed49ce42bb862e0aec0cd804d00a2156c2af85ef0be61644ac882110852030218bc04d002a157c18b83bf076f1094bbd43b5ad9238a218bc04d0abe5d1a164ce9307924162163c2651fdd0b162af85ef0bfe17ccbb085f30abe156c0f0801d002e17bc26a82c5058e14b426984d10df630c4355804d0032156c2af82c908ae0924ac042c9876e537c24842c7931a491461842c58a5a01342af977a8577007400b85ef0bfe17cc15d8c5d0856135215dc55f009a0aec2188c2085771bec026801d002e17bc2ff8401094e157c61095892b1a396c6f59580855331ac637873118c10a962af85ef0bfe17ccbb042a3872e3152130c7fd1aa90926b648deb1c520f546a6419b83361b4c354804d0ab6157c2f785ff0c0217cc39282d504c256020cdc6d3009a007400b80150ab6157c2f785ff0d2213dc0cd84330e3e5d4c20082490a025b246f583bd22d1066e2f785ff003a005c36986a9009a014400a827d05aa066cac08d8f018109be13a80c084c30e3416d801d002e00541308c3b04de30842c8922284df005c00a842f077a1144a12426185b61c7c6c7858f1842120c1e04249a96a007400b86a90e4634aca5642438d5a1b5c6c6423f8492169452e42158842125c90441db83b609b4000923e840b0e8c40342018da61a243854185934e1ce44d140678116019cafd418385f64b240a14171889a11aa0a3c2ed0d0a070c2d482a710261f14163874f1881050e33c86b6827f0bb406c868106864b8208ec1010589046e2e68e0281bb111432240ab815609da04fc1011a6102661ae975a812f076415d407b8d165c32036c2f10a6207f40e1868505461ef43e1883f1076214c2bb854f0506172c20d93a12aea179202cc1fd0b460892009c38326da01ec19781ab034a) (ReplayFast.packedGroup 6 0x1fa439d894f128a18d4a9b86148cb302bc4a780af1109185605687fe8b5f1a9c1fc83e7075600ac1f786d9272253a223ec9f914021b344fa42878e721ccc53985fb14cd02be11b88070a9e02bc143898f08fa106c3fc447d8a9e11f44d586a91c2a01dc4cf447d8e66267c2de89a2850f02bc11b88070a9e0fe41f7828708fa16bc35385bd1c2a18c41338dfe88fb00941f786a908fa385405682651b2116be1d583a70b5e27d450080770c6a4bbc70a89f10c2a380223ec3f907de1aa423e8e150c6a18bc16b86590bd116be2d7873314be17ec4be45af94ce17ec4c2447d871e09f2143c237100e153c01283ef0b5e106c3ff80ad032208a4535873d0e6628eca9b8a728453153c44a87390e5e54dc53741918a9e27f44fc872b0e6e2804a9b89ea815f08dc403854f074e064411482870aea16bc20d87870ff218ec3ff80af2e960e5c1d0441b87f20f9c2de85bb0c0d0e864fe85010c9a029c4d942c784ca3fa2143c54f100e08dc0c88229050e0e843f842878322153c403823704520f9c00e809b0a9e17ec20d899f04ca02c47ec422987ee00941f7802f04aa14f42ba896512fa244c39e873312da26148f7920712c2056405685e52ea23f6472e8f50832308dc403854f046206448f782290c7611f405b86b113e908a61178287045208c41fb802507de00bc06080ad0e220c92143c3e7003a0a1a0c8c807046e153c1f3801d03220a1e128809a83230a1c11782290462157c1fc83e7058e182c0c880b713ea0fe42af83e70c165d6c11883f7003a0fbc01786c902b252cc5df81ad11351b261fc822904620fbc32c862f0d630e5c8868eb72b563f6232cc3ab07de0e9c2ca947d240e52ca0c8c02507de17a406080ad0322376c20dc3970cb10b1e1178229046201dc31d80c1004a0fbc1d380ad0322379c6a383cd1bdd0a1e118855f07f20f9c1d386070c765d2c1cb8500846f201c1fc83f707ce0ea41638305046e15d4143839f2c3a0b7c16a838306fa20c437292e70c0e18ec20d823113da030220dc255074302e45134287900e0b1c11b857507260fdc1d0802f074e093c1a681570d62434484186c90b5e436c13385d108360a1c4c588d71ca21ec2364c37f041209dc05a8d9e8b5f0fe41f383ef0c6a18bc2d786068d63201c16382370a9e0fe41f386b10c6a181c2dd87b48d630e6c2ba825307264dbc41886b11ed239747f746b1ab72099c364457587f20f9c30685b92f1908de1638305100e00c400e8237073e0d641ad896f12f201dc31a85f31c2a07cc7008dbf26e235ba29ec3f907ce16f42dd860a846f04741fc83e7075600ac01283ef05ba0b7c16a837f07060e041be93911c2a02b411b89792eb61e542ba8231120200bc1fb8159003a0ea41d380c1269e22740d580ef1e3614f458586b0913b007401781af113703bc78d88f68f2b0b5416f8e15060a0b6c1c1837f004a0e041f780ad046e25e43ca8234846f0eac1d386350bf64bbc4b98985046e2562163c2c7129e22162fd89368bd35b246f542c7900e04742a783ab074e254c4a78635058e2544395873712aa25141c187230e4e54dc36286df09c213e4482893d12860a440818885059e0b9c18382fd0b2a228449d894d25da21ac2f48279127122161c1839f065e0bdc46642c7900e253c4a9811d0bc20fe41f385b10b6e0c244a6860f129214c433e854d1076221444d82c7073d226e184832f069a233449e86cb0df2130cb7b8940912f1cdc4f548958e721cec51a4891917a1ce44564831804a0fbc0d280ac900f04748a446af871a4dba163c94d004a0fbc1bf8383070224e44aa9303015a08de30a82c6823b165c11b86af023a201c2fd897d0b4a20c22c6c6230b19222e1d583a70d56164470a8887859e4962439c3ab074e27c4105893e906317cc03b854f07560e9c52086ab0b1a16443118e15059e0b6c528839f0e6627ba403c11d0d5e08dc2cb854f07560e9c41888730b1a188c44388070b4e29343958a50900f201c2a748878d5e04742fb897d0b5620c2439c5ab14a920c608e86af046e165c2a7883114aa1e3452c8737036228aa418c3ab074e20c42c6484387560e9c520820b129120c61d583a70416188c4a889530e56255208ec59707560e9c08e8591059e1b0a3f4c9530e5e255208ec6af046e04742fd8972823b165c11b854f14b2047452d872f24ae27c208ec23714b21abc2cb83f907ce04744f8807b0026183a08ed28d13821a042a783a9074e0ba439d833f1456491c4ef88b7141a4bd43e2874f023a28743eec4f909151abe2a785970fd208dc1d583a714a6082c2c882d7059e0b6c3ee92d10d5e27d41cf8e150f6b06c43bf42378f6a210c43988310b2e1ed442188730b4215c45228a5f13ea0c1443a854f07f20f9c1f7860d14c607743959419046e299c16d82092f3d1fa61fc83ef2a121fa243ac60112f116862d08a5e90e7165c3ee830913e9210e3da859707f20f9cbb0884290c716744a748438f6a1abc418c59914bd1abe52f83930b2e153c1d486af0e661e1c5228a670c021aa436993b51be65602414c6a910431b4c504481d93f216644f7480585d235023dac7b5100a166e2cd96d0900b25ec3da85a30b3625223dac5f70ae220142cb87f30f69206606f903290270d9c96a480794d629bc397872d13f206c451a4805a5ae17dc2b887b68fff)) (q (ReplayFast.packedGroup 6 0xfbc1d385c1014e1654a3e837f2c3a4db416582e7060e4e444e28a450752070c3428551107a209c3a8886d054e035411b846f142108de06f86b71179029e05782170c024f64036835b07f20f9c1d5801d00560fbc01783830da64db41cf823705960c1c9c893d501ea29144e288bb1422070c40c406d80da27d4057806d014e27e417c869f0a9e149c23e8659023a17842fd85f70c6a27f44f781910e6e19d448b89eb05d616bcb8387e313e21b7c27c81fd0a62273c4f3854d0522106a175c02507de18544c740a78cb2029c293824f065e01b4057811d0bc2153c1d386a70cda01dc2fd85f70c7616c44fe89ef13e207f429882eb0cfa15344d9883706a2385c41f87d5139e238c97f8da10766245c08889e685d70e9c17586810386434486983cd0f4519b603689f48cb3029c293824f00da02bc08e854f1bfa37ec87b8e150cb226cc0e189ef0bee1d1c3c3465980da04746fd80a71bfa38544fe85270a9e0fdc017928d06a227e44e788e302ae1cdc84d89eb027618ae0d389168a4f01b44b240a780da029c4b243a1806200748f840a7814e0e8412a441b86ea20ec08187cc874301b420d89fd0742029c057811d0bc2153c1fc83e7004a0fbc0e081e513de181c2a8883d0f4a149c4c7862b13f21cdcbb989eb00f21114abd80c08c570fe420d83e707420794303928d0b6218aa293c11d0382178403683a103ca27bc2a88837107e0fe420d83e70c0e27f4057854f0b5e27c442986130c56442c94686430de227e423e91530e6e1f8c29389ea8c570e840f280af042e50842e245af87560e9c31291e2883701b432c43a1814e02bc10b8031003a4aa405782170a9e0fe41f38031003a0e840f882370bee5d843c343a184aa029e03680a713e90bc60e19750814f01b4057854f05e2029c4d942f7a2320c5484b42f18bee27bc2fd825103860e8486540a780da17ec4fe85f713de19f412880af023a153c1d395df014e27e423e89cf0e6e0a4436589eb05e20e3c27f819102225304309863513ce27c455b913108f24562178c9cf07ee00bc48b81590a02238c143c13b211501b633680af0b5e04742f0854f00da1d0414386c90b6216dc17882f714e61cd451d42f78e761cbc51f42f1834e0e541788217003a009417b8a7314b224bc0d686a103fa2304042807d01fa350caee42f7872a0bc410b801d004a1cbc52d8a51126606b435181fd0cfa14c446180850a9a01f407e88271a861d2a036c66d015e16bc10b854f07f20fdc1f383ab003a0ea4012802f00da181c531855d0e7649d451889d9034e06b447b8153124e22ec042813b00fa3a62036c7130cda02bc2a783970b5e047431a82f70b6216dc20d873b14b22934036847ba842272220dc5af0cda02bc31a82f70a9e0e5c1c9847b1476069c20d447b8cda02bc2d7863505ee16dc2d8854f072a0a0c178811d0bc20ea41d3862b132e28ac51497070d4607f433e85310d8a1b7c2a689d3106e0a4441f87c90ea64bfc07d847b269e286a315c5af0cda02bc31a82f70a9e0e5c1c995370837508410b8237042e0fdc00e8025005e06b40a98085083647a41b142f78a9e0e5c141839307560e9c3fc862b2e0e1f8c3c686c50dbe13840fe86770fd6225439c822909f227744958a2102060bdc47d47eb94d6278451d81a7035a23fc4979255118119de39d873d14d519b62a780af050616bc1c986770cda1fe43c3838d0c521c9c321852b0d632254535873d147519b633b854f023a0e5c88580af050616bc94687470cda1cec358474787f20f9c1d5860d0c0e093c3f546b1a51a491c35889870e8e26ea358d28d13be1ac23cac07d1d911ac608e801d005e03d482686b1140e037c45946b18d6226443a3c629088a190a358c0df01c2226233bc11d0a9e0e5c88580af0b5e00740178741050e1b24946866d0e5e272c4ef924701ea286497288c28cdb26044e485f7049e5a9c52642878e660a1c4c245af8b5e37dc6f98e148b5f441c1cb854e88373adc10e90ca846f00c400e855f03e102be20d80af0d121a9c11b83f907ce0eac00e83a900560fbc017921f28424c34165830d114238549c8893b0b5e11ac49e894101ea0cc406f903c815f08dc20d80af023a153c1d4866d29960e34a5a84e114be0bd439e8a31240e13e44938a1f020620542ba8a108cdb153c2f0811d100e08dc33686b1083617ec1d580af074e18d48f1897d05ea1ccc5288a5b0cee14c4aa5854c8d630fe41f3860b050e297a336c2370836153c2f987470836201c05783a90d520e3436992e705ae17a429ec0b704ed08de20d8237100e047449f866d0a7a27e42f083ab07520e9c4fa85f325de27bc4f886770a621534413886d0d6222b4aa789e70d9b0ecc89546b185f630f2336c237083619662fd89f48aeb1a4c336441b815e08dc403811d0bc2153c1d583a70cb215d420d87870c6a16e4977878d0d6227e423e89ef13fa06443f1867d0a621cdc48b84e10a9a27ac41b84f924d6279c1d9810309011ac62a788070cb2106c2ba86b1050e1b26537872f14d51ac60578659100e153c11b841b0f0e18d43574659815e08dc403811d0bc2153c1d583a7127e254c3c987e90e7618ac4a78945129a18d42db95370fc6252448284e109f219f429889430a9a0ecc081883724d61202057c237100e153c01283ef015e24fc49c865912a6) (q (ReplayFast.packedGroup 6 0xea4373872f2ed6240c1b1914b24ea1bb4346904b01be239a109c46511f60804015854f00620074923930d1bc223fc34588f7229616f437681f10426435a232c201014e238c015854f0e721cf439988ff11d6240c38794cf240e0cbc34986951192239c46d8d59113206b44754201814e238c2a783f707560ea401782a7040223ec39e873311d6240c47b84d30d52481c369807711ce054c46486ff14120ca434a88df11b60cc46ac81ad1131080605388e3054e00ac2a783ab07521a9c23288eb0e6a23dc48180770dfe0802232c0a711c60a9c986889909a6239c017801d01e2508446d80df20910a9e2a783f707ce00741d4802f11fe137439c88fb00db34f4a10868d00d9029e0d880a682e7037c39f40a7854e05cc053802b0a9e0fdc00e802f034a06ac9b280ef282e0a5c9478a3111ee2764493813b213a36dc8458a090dde298c369942114ce0d5e3988a5e854f05cc01583f707ce0ea4153870f09ae0d463498470854f153c053877f02e60c0c0d281ab054d0bc61fb868d2f310bb66d486fe82e7029c4bc832f014e0fdc0178357069a0d6c4e288f702ae27645318681034a06ac0d88927117628c4176817284ff06c426d427d8a9e007401780ef01ee06bc69e877e846f0dfcb4040a7814e08dc13f827d0b620c24015854f07f20fdc1f383ef074e06940d88013017a02c428886410c6658741ad95a509b61d247ab864e84ff09f4015823704b600c405385b7003a16f4937427d814e08dc2de801d004a24dc0d588a5010a01f4761423780ee08dc13e81b107360e7413f802b0a9e0eac00e83a9005e25f44b688d10e621cdc4c289810d5252d43698c970dfe502c384811d05cf1a4c07b427d846e153c173883103620dfc4be896d0e6209f4314898484fb1cc439b898504fa2602173c88705ce0dfc13b42e7846e09fc05385970056153c4be89590ffe18e40d281ab0362030448488a512da01e417d80fd0e621cdc54f8985130219cc955427f87ce007404d4237805608dc554802b046e096c05c83a70ef109e607e8d30846f153c0d8835b0026106a105c4ff14d9066e1d583a70b19029e1d3820b024a029c0cd802b04b5082e1d583a7014e066c44385910056082c52988f7005e0fdc0d28153017e02f492d977910c61684522868b2e9d082e3228aad0c79066e053802b07ee0eac01783a7033625e44438645034a02f42c88153126e23444b985a32ef1066e053802b07560e9c105971d26ae496c1c18831017e4c0c32287ff133d02be4a98a4d2e8a2722053d1490a9e0fdc1f3801d005e0e9c0d281ab0362054c053835706b603bc26d80af023a02f4092c0b9184102be1fb88f711d623fc092872d1205029e01580af11a20f9c00e809b005e0fdc0a980a7023b066c68440af803a153c01780ef06b24a343bf841b0c7a188c3db40a787ce007401783f70752135c26d869306b201b607784708057153c08e806d005602bc89e80a71bf637f470a83f707ce007401781a5036225bc26d81531ece454c84d851f02c623aa053c54f023a00ac03682370356029c1fb801d005e442cb0e81a503620c2417e80ef02a6413484d815d11ee23ec47586290e62240a057c06d046e0dfc0d580a7023a00ac0578279110e14f213ccdfb1bfa085c00e80250da2093cb9280851d9108de08e802b00da02bc10b801d004a20c40d58237010a3b2406094272e4908de08e80af00da00ac0538dfb07f20f9c1d583ef074e18dc05f862f1d92222c2c897250c1a093c44340a7805601b4057811d22ba029c11b8fed04da267c32181ab017e1e544534237814e20c403640a7823a00ac6fd8dfd00da02bc1fc83e706fe09ec13c88871c2a02d47649725049e183405b8642805700ac1788237014e18d403683510a9d00ae13f82f1046e01b42a783ab075200ac1a6978d0aba49d4232402b85ce09fc1788237014e01b42a7802b08cb06c420dc41b08ca28fc3958a3a88cb1cc439b8a72883729ac537872d146900ae41883f7005611941b342e784fe0cbc1788237014e18d403b806d0a9e0fe41fb83a906ae0d2cbc682e706a220c413c82e303564b9c36286e52c2a13840cb81b10742260439b897c8743247c47589d3111a22ca1a8c27b0ffe269c4d187370362265a13fc06d05e2029c03b83a104fe0b9e1fc83f707520b7c1c1837d0dca4b9a13fc351014e0e842fb806d110e18d413f82e686a3029c03688870c6a0d421d0c0af042e029c31a83ab074e01b44438595046e17121a8d61b10610bc611b80a70c6a01dc03680af042e0eac1d385fb0be60e8448a96b11b7e385444385950b890baeb0b880c846f029c31a807700da1a9c18482370bf63854b0e883105cf1ffc4ac423780da0c240578217003a00c405380770d4e08dc50496830d1e01ec31a83f7005e0b9c1cf961d07020df441881590ffe266c4c382f113150b9e05380770d4e08dc504868f0d1a01b403d83f907ce183c31d863507ee00741f7802f069a094c1cd81572e4203dc39181a503621444b80840d11d508de053806d00f60fe41f3860f07ee0b9c1a680130dc9029e03683f907ce029c303855d0d6a08da173c30907f20fdcae296f3073d08de0538236854f298c4e288bb11ee249c07e813e846f01b43da854e814f25e4036890100da0d6c44380af042e18049ec811d0bc20fe41f383ab0056) (ReplayFast.packedGroup 6 0x55c17c8779023911262a78463014e0b04100818513ba297c199807705860bb43278355875238ac31942ed84020eac00e83a9005e19f426986ff138e03dc50980e11b550b0e100802b003a00bc387867d09a6271c07b8a1301c240f20c2c201014e00ac2a7801d005e061416082c308c61b64342953901ee0d4450989c701c20cf431e82ed20790b0e2a780a7030a0b04015801d005e27e4500872b13fa1b643429539136603dc326870f06aa2592160c5a1271d0616053854f07560ea493a8a6d030a0b0435889f9112e27f2160c20100560fdc1f3801d005e1a1434980f709ae1c3c1aa809b281604720c2c48b23d102b6053854f058602b44fc89fd0e561cdc50089eb091647a410080a7058602b44fe854f13f21cac500802b22961bbc37486ed0e6e27ac245862b02eb273c09d831b0c421f6a056c02b0a9e029c161878700ee08041fb83e70d62118c354848b088a19048f4817506c602b438e871f14121a6c26e852e82eb15bc35840ad8a9e0b0c23182010d62122c22483e723d2029c3c3802b088a190431481850c461e34309808d0cee165c19783632b4a02b432b86c5034e0614101914b050616343c9885705fe2104160878b0fae03540ba86ed13c20c6c49740ad814e0d8c2a787870056111432086290c461e3410186a9229601dc1fb83e7004a0fbc50487250d36138427f84dd015a0b1c37687ea8893153c16186b108c6122c8f484490586029c1b18658889308042a782c30d62118c24580a700561124194865906ca19e615982588cb308042a782c30d62118c245856f834e15bc39c89dd050e24aa2b7c9e1050e24ba194c3ab07520ca415b927489170fdc01781570416054a231c6c90e721ccc539444987ee0f9c1d4811d06bb15bc26e42c38b2e0804015854f07ee00bc32c867b052e1a54342815710521de416187330b42278c17c811d0d42134c4618a1901b6412217cc2970d2a20a41f3801d01360d7414381a712650b0e14b86951052029c015854f07ce0074500873113d6112404d809906ba24fc38782c305f212e426981c103ca27944f781430cf2118a224c0a70a9e0a5c34a882914021cc44f5802f04020fdc015868502ae0ea41d3811d0d42134c2968529115a279424582fb0cf2036c22489e68ef300ac3428201014e153c3ca870f06ba1de439989648f2b0a5c34a8829005e00743ca8a010e6227ac26980f1035a27aa3cac2970d2a20a401783f702ae007439985a113c6134c0788779050e068c4994779852e1a54414835d130919ee053854f003a00bc33d80f70d261d4c26987790e7a168451886a90da601dc504477993d61cc46f98df7104228023a9c01d005e03dc382c693075211aa33dc201014e00ac1d4835113660bbc33d864d0e1e0cbc976886d0f7e31c423789e48c9b153c05382010ea21c14500873113d6134c4f280e105da40f419b864d139d1d4603b89f48e0b1b4c35483f707ce0eac1d4802f0dfe282434989e509ae0384903903d02a60cdc19489ce86a3153c1d4873306a21ade100802b0d6e1c3c38286b50e93080401583f7005e1cfc0ab8747a81629b239fc3e7023a569405c80bd01621cfc8aa815f21391cfe1d3873f225a435c6ec8fe88e7f0e9c0af90951d320f3484b470580561c3c10083e7074e41148278705023a569405890331bb23eba382c02b0e1e0fdc0178157063a0d54a0594b513091b461d39045023a02c49918fae8d6f08041fb83e709ae1adc368903d067a0ccc4e589af0a5229b2368c3f7005e1ad4903815306521b3414389af01c22742143c333050d1b3648880e112311ade1fb83e709ae0eac1d4802f0e0a0bb435a86a9240e49d437f815300ee36d4493813b13b11ad650c80e113950bb61d583a91b560bb232cc201014e153c1d5801d075200bc4fc85a30cb2134c509867d138e03dc19e80e11b5636a435a467d8a9e080405389f90b46134c509802b07ee0eac1d4802f052e1a140ab89dd066619f435088bd01b636ac35ac6ff20791a8634a829707ce0eac1d4830128960b0437f95a51b6e36ac0ad8d6e8cfb0074017867d01e11a1634a86d906a61c2a33ec5a307ee00bc0ab89dd0666193c845813b0cdb068c4954659875238ac015870f0a9e080405389f90b4618f436c86330c9f0d744be46339426007401789c701ee0384319463d942600ac387854f0402029c4fc85a3003a00bc3848695138e03dc070863306aa25f2319c3f7005e055c4ee90230276069c49545a387ee0f9c00e802f0b4228d435486d30b4601dc50486930d2a135c07b8a13138e12fc30ac0e12095037606e86b08b770eac34585b70ac9168e39e8a5e8b43168451f87331469168639e873514dd16465338735146116363c387930b1a293439c8a488b1b16e42b4455d94521cf4524455187520e9c3ee454d87520e9c4dd89cb13820ecc3ee89b68a7b00ac06e4527871a18a49b744c9861a0ea41d386c32a9e16d451186cd14b111f6346846a88cb0eac345856c84270eac2b2856d0b7650ca100c0a70056153c471820108ca23ec109873b0e6a23fc4818689299d084e23288fb0426508446d421388ca23ec100802b07f20f9c00e83a907de00bc14f8213113203bc23e88ff0e1e1a24239870911ce4d9c06f904f2096408c24c84c901430284411447d853e119447d8201014e238c015854f0756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c1c3fc836d05061e4c977878d014e080c3e440e18a9e1ce43588463075211c4a618a21020204fa05dc54f06821ce401583f707ce137450984c3208202ec79380e1207604744be40e1874e415c2a783930f0e1ce401580e120fa18ec1e2906081c307042a7846307261e1c01585e10a9629242c682832e9a5c1c3fc40bb874e415c1f3801d12de569483e973f207637647db405d813605bc05d859728420b0c23683410a9e1cec1c9802b02ea03842d885bd0b6e0a1c02e86ed0dd6130c4da8a0d1282282c17489a10a62070cb1187c280bb00741d3905720823c9c8308e9106c625bcb9f841100ba0c4c83e93bf1f6d03861d380e114210a1e1d3828701c3130c0709056850f11145034175858611b42a7873b003a00941438085035a00ac2a78175140e16dc164c3ad14510a1e01592d70b7a061652283ad142102ee0b7809b05860d04015854f003a0e9c0c2907b20863ca416486ed12de02ecb554185878e0f541e88f211d1602ec829416f81360b0c236802b074e05bc0c28201a0ae0f1c83d418580560e9cbb684c302c628642459025078e40b20b7c09b058611b41d3816f2eda130c0b18a11143216c42458551141a40941d98a0282df0b0c836411d874e415c015824f0d663edc05b826a81c30f24748409b813650842a78739072603740708a1301b622440d686b081c30ea434d847281bb0fdc1f383a906b9026e1a0854f0e720e4c01583f707ce0eac1d483a7013612e426d84dd05861e1c23189c7051e0ba434080d911224ba451084710d4a195c34b970714921fe41b682830f264bbc3c68203014e1f243e987bd10fa2124402854b0a8e1be442b86cb0c260e244ee40a7820619b204dc3410a9e1cec018801d074e047406e846d0136029c18780e1091615446f0924702de1a2c4bd96830b62130c0af8a03141626d44a08a0d03860ecc84240e193760384503416f814e00ac1d38de1248e19cc345897b0b2e16c40b780e10a9a45c20b7c3a7141626d44a08a0d05d259b40e181fd00f21e8a06ec739138e0384056c46d1425029e48689b501b222ba04dca1101c22712015c54f00560804056818501ba0bb404d82c32296029c53986ed2096047623686b4814f00ac056854f030a026c08e87410b76452c10082ed0586037405383f7005e0e9c39789c9149a0ba419e828711820364822903d12420d8c3e283130f1e1b4409b8153031605bc36d8fae850f00ac056854f030a026c08e87410b76293406e89c905da0804018801d061e34f450b84c92d0603843f481c32065047610080ad01360bb416180dd014e00ac2a789fd1366452c376904b01b203844568d3d13c9026e17680dd030a02b43538201014e00ac2a783f707ce0eac018801d075200bc344811d050e0ccc50486ff0db2055c17c809b06a24b6c2dd954c86a316444fa433380ee16443a842f985f234847a8815d1e5d0be681e902302c23c7a143c11d015a1a2417680dd0d4e080405383f707ce0eac1d4930d09a6069cb3d82cb14121bfc36c9049005e0fdc0a98a810d9a0a1c4d780d911550476056868905da080401583f907ce0fbc387870926ce047405e80b105f2145c39f904f208e293c7d742f987ce08041fc83ef015a1a2401587090e1e4d9c176811d014e037405c95a5075211cc0c2854f0666067c1a882f913ca2a0425f904a86a327ac45989bb0b22036496d8e89206608744a24333875202b434482ed08e600ac38486d907f20f9c10083ef0e1e4d9c06e833313a626ec503891f01c204ec8114333875202b434482ed08e600ac38486d907f20f9c10083ef0e1e4d9c06e80a705f2273c4d989e5257a245a17cc2ed01ba153c39a86b685db0374056801d005e06420c2c0dd015a00740178185032303dc69e80ee830b029c0c88185136627f405682010056153c1d583a905865dac1b192750d1a27942618614832302b401583f707ce1a2436988290e120b2cb3d4185815a00ac1fb83e7003a00bc06e81851a7a137407b81910402007406e802f015a061469e80f707ce0fdc26e80a70056272450b833d01c2413c81e904b06c612fc1898a3b09161b420c2c0dd040200ac00e802f01de0bb446089c9030a036482742ed815a037400e802f01de0b0c01581918322452a161c3f707ce0ea426e868d08e106462a786ed04020d048258749221d061610080dd003a00bc07780a707ce23044e480d9067a40f41b1831314da502c98a86d082eb298c39d8a3081bb5084056c0a70056153c0568175030a03743c3418582ea08040c2819113ba0ccc17c802f07ee055c2a785a30586481c495813b1b6a20a4176869506a906460ba82f9032211241a882970d2a20a20c8c175015a153c05387870a7a1ac20bac2f9005e08041fb818502ae02b4053802b0a9e0eac1d389f9139e1a7c148856f0f0e27f4280914b033619d437486ed0e6e1e344f58175122e06441c7811109fe184c31489e70e4a1fe432b82030aca27bc40e853110ae44c48ac884108f220e22b7c0a713f20be4056875110521a4434a89ef0cf6169c2cc887288930be400e802f0ef203dc3498df310510be6056854f014e0b0417c853d13e90be62a780a7058208040c280ad08c6112439989e314ce0ccc03b82f9220e0eac1d486ff2a761aac6fe8a510b32296a17cc2f90ea60d4217cc54f0e6600bc10083f7030a) (ReplayFast.packedGroup 6 0x1a2c10941e3818e078a0fbc383192d070e20589ec834715642bf4105820a34a20d0c4292ea5064620190c280df09cc03741758d125d3a0b7c42f1b11026e373809a828f0a5cb7f40d78f36035a0a1c42f2cb5050601e9324824700f4a8b412185a2593a08ec3a30525045e1f594628207058495c40dfad6224da056c2c9140d026e02e83f707ce026c056810313d627d408b84db2842037a08bc0a713de00ac69e83ad13c9037e4d989f5003a00bc456811713ca03d425e80df20d9045e05389ef07521a34239930701aa24fc03e8146820702b402e809b00da27941fb83e711c6137426181ad11c6279400e802f115a03c437b40ad8362026c08883f707520fbc1d380ad05ba0b541c1838106fa04841cd8a3f13c624cc288868f0926272c51283392e7102b604d8309073e007401780ad02064db40c8809b05e2029c088802b00260382081c1110136040ca108366820700bc4c28747022d02b64bc809b06120e7c9b6827d05e20fdc1f384db069a0444533832f00ba06940d586bf0cae408427080ad13a61b2c1d040ad805e0fdc0ab8883138a276450892bd124d026e2a780ad0e6e044402e81410f0e28044f5809b0dbe29b4a30820b2e0e138427c852b0c46245c3fc89e70f1a0de40818203023a048c0d688ac82471a7c17d81230eee49aca5387c8823b0e9ca98409b8a9e02b439b805d028227ac0d38141015a00bc1fb815900ba245c4e786cb11c6140418d813b0fb21f6c3e0878f0b0612e426189e5013622b408e89b308da0bbc06a89a081370dd4148811100ba28042a787870136311a0a0c54f015a1cdc0d8841b0efe004c4b640d986fa0bf41a5839e815b044402e89f914de0e0c056936d12f902b64e380ad068623ea056c9c7015a050445e839901b223ea0a0c05d035627e208bc383258102b602e89f9022229bc1c183f7005e1ef43ea80ad117a0684495815311f6368496089dc815b045c3e2874f00ba27e44e381b107ee0f9c00e802f034a24ac26d80ef269a02b2088c05d0a9e1c4c088841b02821cac0d889f88283153c0888713083601740d889fc82430fe41fb82df06fa570208ec3a910b5044608e806d022200acb858184823b029c08e8a4d02220c2401583ad2dee285a08ec0a70222153c396811d145250840d780a7137e01b4505801d004a00bc45a80f501be495c2de8085129201f4747411d8a9e1cb40888309023a0484b7b8a0682430444a1081af00da0c244da88af00620074012897b2d06250404281c300fa3ab2088c05d005601b44fa89e5014e512202ec02b0a9e0174389872f08c61d0403680a7015f285c1d68a4c80bb0174539854f015e1ac41c98a6b05ea04445268a6b0a9e0ea41d385a5262621ac43b883f24d60484a9b892f28c227840a087dd1445050634f81032ae6153c1d583a703ee16543c6820307661fe424084e10fc504863c386130c52188c3fc878d0406215a088c05d015e29ac17a854f0d620e4c53981110f26050c2a78393015e0174539878702821e343588a6b05ea04443c98121071a18a4b8387272a6e1b7c27084f9125e2784511836f05220ecc081826282870a0c3fc41418b5a066a090c78703fa07ec3c685af0ff104462a7878707560e9c977878d0222080c29387f8822329ac2a7878707560e9c977878d0b7204442cf83a72b8e0502088ca6b0a9e1e1c1d583a725de1e342cf85b90d3e23040908a17028621dc0888141aa56288a088c3a709f20444536892f155e2782090c5b907560ea434b925d24ea15ac2fb89e10382077c2f78377139102be02e80af014e298a057c05d015e298a036c01d075200bc03640af80ba29cc0a08a59149a00ac1d583a9015e16f44a983ad142e1a3493a812113c102be02e928d149a00ac018801d075a285c346930703e202ba0a0c5b10335048669e88c105e601f423d859d03fa0cc409040e194a20eb450c40a781c2050202ec05d014e23da0a0d2d70b6e1fca08ec3ad0055029e02e80a7005600c400e83a9004a00bc15388d101c25dbc1d6847d11cd03862fb85ba81bb25c41d689668177248c1d68918814f153c39c88fa8137026c31186290f1a080c3fc409b83ee153c1d583a70b2a1e3410181fd0ff21abc3c9405d8a9e1ce41c9801d005e0d0402e80d501761e1c35884630916029c077941701e20ca44ee836b01ba24ac1c784ff2982026a06ec3a90276050425c846a814f153c05d86b108c6122c1c9878701aa0d0439c83a7034624ac06e836f01da4ba44e380a714420a3c17489a113ba1a9408187bd0dbe29b43e487912e0e13840c382690ff1037606a8341003a00bc07b8a130652130c4ee836b0276050205dc01d005e02ec69e942101ed02ee00e802f2e51026e3c6809b0d46153c358846307261e1c06a83410e720eac1d484b908d249d44ee829106d6029c07688bd05e6050409d892b045213ec3148a210ff204041019280814f03541a0801d005e271c07782e913421ef43ea8da10cd9026e351854f08c61ac41c987870e720ea4235924f0d36530cb8389c714421fe414782e913420db410187bd0f92040c495838f23d901762a7873900560fdc1f383a70136017405384dd142602ec2618200814f153c39c846d014e03744e340a78a9e1ac423183930f0e0d0439c83ab07520e9c14782e913421ef4070889125d2288423886a50cae)) (q (ReplayFast.packedGroup 6 0x11d638683ef88660fba239c4af06a5119612793ae889b1aa406495d323de49d4a5d844d26c910de1e28f6087df12bc2ef8352859310dc20385d70c6a0ea4a8482c92a3e0fba231c433094a4ce4204808706ee177c98c94a088931ea4b1b44458192517c1b644358866542c99c441b8032520a200d5b91e910fe62199509245e0d4a1fbc02b08790fbe383860687cf565c14541d38d561a9c2e240138026074a033c01300cd0f660098434878f004c62c43b98026192a1d9c0131bc50eae0098d9c821f004c08741138026044a1d4c01324650e9e00983b88743004c91241478026051a1ccc0132dc50e26009943880cb004c03243818026558a1bcc0130da90dde00994ae86db004ca1e436b802648b21aec01327250d6e009928286b3004c23a4357802647921a9c01308010d4600991d88067004c01943438b9a57b49aa91f28683141404d433d849e52e2199d4a528590b260098635080e48cc2ab82c8829b09940a642f18a3a290c99e843c829b0c5424f817d28361da43c187a905e20532194c5d104da58dc3a692390f521dbc3e887b110b251b4914941b09460a2cade861d02f637341cb956085f71da49f242f5901620243d487672452002491042f1801a09120a4c76d02910bb6371832a85a71154ac042c984aa5292160c39705190af60b6939e852709c44c493b68523196c25b428f8ba2099cb1293a2850f02c47be427d82fa10840b193e8846b2f745da8283178908a62288453284a5dd2104d57f07b253d2101cf91149e3c3a0fdd49d06a64ac20c2c5cb245504464a59365096a2dea07ac01328c25b8c53640df85fe077c15e40af910e4ab2053c5b52601026e009938d2e7a1c92036c33f0405017605e8f60805736ec4054013802600aa018c5cb06e2178a017d44d1011004e009805c804b0824317401dad2a41ca009c01312021a24164854f00da1a24353802507560ea435f82cb0dfe1c1400e8445014e026a00ec02f28424c3400e83ab00da1a9c1d486890d7e0b2c37f870501ea02bc01883f7030a11940fd824d02ae103447b40ad817a3e2a036c689006200941f383ef0e1e1aec03685b7177901b63449421261a00c43878025003a0ea401780ef08e23c742228184806300940188445002601b443a81848063004c0128031003a0fbc1d386a7015e52c4a5980770bf617cc96d8175251a385430880df015a43341e390f6815f0a6436c80ae81c30b4c16f839e815f1a9c3448a08815b17944b04025874e5994009801d004a02b4042830d243d02b69868012813702b4070864680bb01741fb802f034a054c0d881ab0026026c088892f284228ec47f83f707ce136c00983ab003a0ea401780ef13920bc40578a1724ea4af44f040af80261a2434580ae8427084c1e283d31da9084e13e916684071a04402950d0de9038639a80e081bb44641e88212817704b404240138026153c05d878903620a1a05dc0bb00260444348854f07ce0eac2f982930aca16e410180dd0e1e08a416095a5003a0094847971481bb080c05d801302221a441d585f30aca16e406e801d004a0e9c0d6834281bb080c05d801302221a442f98293259609ac2d480dc840702ec00981110d220eac2f985650b720a4c2a78445058208a406e82d305be0e7c1ad820284531c3cab4820386b250ca0cdc26d0082505205dc19b017e066c05d801307ce0fbc1478203088e134c0884203851e066c0098031003a11142a7811105820a4406e86ab05a60b7c17185c5073e08d41ad835903e50376009854f058204441fb83ef0452142c0d2820301b90a461d3965c851f02ec00987050221066e1d3819b2cc908a62a78229050f0a44533422987ee0eac1d483ef074e01dc37f81a50a22124c16882dd073d066e009822903360b042a7419b835602ec0cd8693075211c40cd8341003a00940428231122a00bc077422981760a3c0cd4213a2320f1488a4203840628fc10989328407080c48f84e71235080e27584ef1435066e0098110817702ec2a740dd874e59a405f966e8177004c07083290e661cc410186468027004c05d80dd033602ee11480bb10f60a1a05dc0bb00260612114c0bb002608a41f7801307ce111c1d3969b1c3508a61438184840706c405640bb817608a400986d305aa0f9c1f796c90406111c29587248407386c114419b8362017206ec77f0a9d02ee04d8a63002702ec06e80770452004c04d898081bb02ec04d8013130202ec0098077050e037205dc0770666111402e94cb10520a1c11492070ce602ec194819b0c8e0bd41768a0b1322259c2fd86410c26188c50682031c610bb619e83ad05da35640d682fa867b1a541a883ad067a26d21a8c2ed067b0cf41a84355a8e6213cae6435191ce0eb44774343810a5992199c07706860ccc2a7434380ee0d0c4fe82870452191a1a1c6e700b90d061d3959a8337165c2d5819a86671ac441482870d2215741d68a070e7a284a114c6911051066e0cd82288653284c1d68a4885f70eb445a42ed8d221a544df42c990520b2c90f42c38d2a19c2153c6d329d10a4e1d585f30ad90a461ab8a30851f0ea42ba42878d2620a213ec3c91dc109a616882e10475098e0c785108453166c42185a514a9017602e809b13f9044604d811114e5082ea98820a842713a4512420bacca3b0a100c3fb2531048616c812083f7) (q (ReplayFast.packedGroup 6 0xf4487b84ef2391193e1e891b48c9b18f47f3914521aa13bc8a7463d8b22534c2e2d56f1ec116760b285b08b2311e42c8859d00863dbc2e2912a8c6713e4854937320b917160218633279e531c2e296688c67010c7f88635008617148b9839904aa25d22e2c04109f245ea2d8c4170a3a223ca90455184aa1b042a84591808616bc02185912b363f8c8988dbd21a1167623c804321c2010c2ce85b11edd16ee0789359042e106a2d8c04322e2010c7f8859700f2010c27796548b3b010c2ce85afab3644a22cec0430b22167402183d122e916767f190d1225a13bc89a4591ac623d722bec2d1091912fe28c849726f655e223cc04322c511d620984171fe90fe618a834982ca0d24b2187de87b3010402d43a5821e0b92034c069019e00ca167c407097d0a561279422847b18141bc929283f71ccc5d14149809a04b414a959d031a198207bd529012a00fc869404380860e94aaf85b0809f0594799404383f6010c1d286330b620ec40a4840b0bae021c2198353095a18d4a8483ef0eae013c058886725ce5e2c23a86950d261a2407980f70b7e171c513823c82930f140fd8043074a1d5c31985b10c6a16ec1d885d7016216740a482cf06264f9413287690f5209140db90e6859f0324027894b2882067c1f884b50966542c4338461282e0b3c338857d0b41084e9ea8478829305241e283b1042644ea0a4c3c5223216bc0b28063083a05221d2c3f907b10a1e1f792e727b907ee14383f903f60e94058859c874b0f147868d7705921642143c28703f70fe431e85c5078a3df4031841d078a0e940fd90e71dba188482f464b81723df2323c1770626574231ec5d7080e0fe41ec808706ee0f148ca83f9080e18cc1ec83c5076218f488c870704a64c5c610463d829a16be1e285af212d18ce1fc85c48c57094c9614621807201fa2d7c3c507923a721fcc3c507f23ff41e285ae8c2b34840b090268c230fc46a2863087f302d41fc45ef880e1c1c2b792a50c0d17966d78dad0ce10fe6a7083f88bc700dc2efd3f5012116d62af857f849e10dc0168f2c88c30324a06445d8332218203fc21d2b061d5403f876a85f71174230883880870f148c982fb008616d42bf83c5208d16d602186b305f70bec1fcc3c5226d0beea708287878a44dc1d880b5298d010e02185ba81af0fbc1fc4043850e17141ec85b10bbe0becaaf85b50086018c20e83c5074a560c3aa876b1d82087403fc0d700fd0bee31a85d7078a178c1e48e9d09320bea2f1c40b0bae0f141d083c91dc2125c17dc2fb08be102c40f87f5008a14fcbc5860b0dce094c265816b2231177e1e28e8d0792411a2e2c0b907b10a1e1e2828701623ff2143c3c5050e3c322ddc3c52325052618a817d029116e6799817d1f0116de8f7947c8b6b0f1487345b1878a541c8cb45af8d6644da245c48b2b0516ae99890d28b5305dc4a545a38116032401945a1ae5e18ba148c37905221c322cec3c51ff916461e293831cd51636b928ee32e4a087c75545238066140622a80d287b30f147be42c587520f6416244e78a5e06ca264d2350a01120612793dc879b3a7c0b18ea0878b0f341e2836d1d8510de159950281db03b40f8436d89020db4273843689030f1423e43cb873606ca1b6c36d078a452a001c36d000601e421b84c9038210441d283c50b1a138a1b6c4c90b22168420380030c2610dc21d83b10b3a0f2c118855f08ca0f1488381610a4612ac064848128be02d421c836c8b3b167400145a18b22000c26483cb0462157c23283c50b3a17448a28437074a137c2cc459d80f210dc26481c108220e94271c5d104ce024c3b1875b0eba1ee442e874d0f9e202c14495bd0516572c30e94d52aca016439a828189c60a043d045918b3a10dc2c8948e8b3b0f1482445918eb61d9c001843b0762476c2c8458d8b1a45522cdd2d302d2592a2c1ce4d056604b4b0c41d3974e2db2001c3c522960f142c183cb2d92074c031809d0992157c11884370822166c3ff93ef2b061da43ae87a90122523c0019051048a1194189910d2ab6058484f459b8992157c20382310c6a175c303977704af508498684fc83a713241d8914d0462157c0e9843b27fe095a2c1c43b0762160ca99458d82da05a40b19121209e15d484e458389920f2c2af83c5046210dc23e858322ae4fbc0b681690b3644322c1c4c90b1a451421b8583220d166e23290508b3305b40b48163223a501481e4591816a095a2c6c2310c6a5ddca10939487970f141e591488b0705b49f7457f82d24fba2bac12d1d9d15be20392028adb11a4a22456b8052001c0f545658e0e093c159836706d20df4196455d849e5a1a233c46726a515661e98e6c897b0064aa244738bb611ca21bc4bd086d155e2e895da8aa30c544af454fa3fa1df22a6d11f279e46f229ec51d238114c68dc8519238113261e284c889bf137ca3d4527a9561d8c3a695b88a1f147477945058eba1ea46b045018de65b3499544c989920f3405a8ec2899313247f344f98a3a4322277c03f0a3e4322264c4c921aa13a69fa94aa89cf104452544c9897a3d8225fc4ab279912f605c96b889474c3c936449392de069c604448ba6ba1dba240d7110a52063ca6e810d0a1d11f605a8fe683f74d1406484ab0812013c0cf81a701de136c0fd942c88c714a4231447bac5651e223cd29301e5) (ReplayFast.packedGroup 6 0x4c6022805302621314029842f1baa1ada098c045085e175ca84813104de446402997350bc25bbc31e968b0c4e540c079804f004200b4065858d0d8207cc9ab86a50c0a1a4c1bc8670826310bc2eb9509008a014cafc81f10c7a5862077c0ef044e08b49ad865500d6014c35040ef80a657e40f8802d037a03bc09894308d6f55240f8801b0b1a53f4bbd426f885e175c02280530d6e0e2c13784c5825a540c01684c48d9358741c1947c898b04b407986272d1601ac21785d7252a178499b9443249e13141d386770e3e18c41bf8d350d8b44940b286a484df0b3416d823b2a9209ba1c5c38f071618c235bc0452d9210bc2eb950900a618f4a81802d018e07c4afa95888d6b05948924025a3d600920b2c6b502ca3e7235ac16d02c2431a358d1250a3a3f02357c69324f51aaebbe91250d4b13445aa8b4716ae1fbc5a246a1818e4a74094810702291a7e7c491a520d61ff48a1468f8d1e3dfc0b58f228d1f05b40b39060809f42b40278f7e8d174fec0a9413d827a04522c6d443077903162c680c507a23ada028c5ff00a24adc1bc802903d51a165988c5b164518f60b781268b1b031475e44c58d2604f223ccd1d1a321ccc676416582ca3d0222bcb1b0e2e2e7a1edd11d224a14740e943b580a6251c172942f253a0ef21c0d6471e5605ac7ce433387ae0f44766425586661822107d401285e4cda062c3d307ae442a022c04508f2031404385d7085e083c12a86350b024cec94a838085930b2419682c9059a0df493c836885930d9c1b282fd24f1083e0628255010e102ca1282c90b1a01c410742c9810e102ca1284b10d15095612a804507690b06ac69142808b095402280431da254c4022c0c5010e01141cc840b284a1a1431e404584aa010c022868f1d520f4c86842878dc60c9a022d6c90592011406282530c7a102c2eb808708660d4c25686352a120a1a022c0c50592094c3ab840b04aa010c1608efb008a3b4c76a8e8b092e0f6c76b93dd262e3afc29f86e708ad0f6e1e88ebe808b095406282c10816021ca128685008a3bdc1e88ec4808b095406282c90582021c20594250d0a125477d82530eae175c1ed95791016203440f87f50f7202c434f8ec91d26011422f853f28ee131234fc21f07a256a473d43db9dfa0f4476342c18582031402180b108ea08741e9869f1fc50b0606280870816509434280b107a65c9433582c085931a3c1ed803905921a3c02186ab0d42105c35246ab87a64412352c057043a06dc132879e8d430f4c7f1469f80ae56ba347c255018a102c34783a105925624107c0870816509421785d726c218d4107468f818a18f4345c08708165094342c42f0bae18d42c0972c8cef47bc2bd83268ba701d42d0420f8b02163410785a08b571894b78458d885e160499d83c30dba368a170c5a105c21234b08407f80ae01fa164c0b101890b061eb8fec818b0b2406290e6844306dc44940c5818a0b2423c40c585923df4110936104be0b2412a803f1dba02443b187b901890ade9fd942484431a1412a82c9007e19dc76082210ba63f92110c677059216ac2608deb1bde0884203808907520e6425382c11a42411cab39553273a477415b846901e50b0633b82c90b56088412a82390b1a03dc3b187b900e20b24383842f22860a24146825f2af62c7c39d8b1484430b2488c803f0b56130433b82551d8244f484b82212df61d8c3dc82c1228516ae16485ab1ef9174e0db82650ba602422d5c255059219dc89c8ec1227a4cfc3b1875b0e9a1d9c34585ab1fca015ca1545ab859216acb74468b8cee0b2412a8ec1267e1d6c3b3913b0d1609847f2468b8cee0b2412a8ec1227a08e42c6842f00e21a2c84b8163263e450c12f851b2af62c52345c2c90cee01c489e842f27fa16ae12f85aa8d0b0b247be468180ae09f233bc2552b190f6e02182551da10b261ed96c904aa0b2431ec2552b110b2616480c087b709541ed8ead07a60f6c86a45c5a8d6058c84443db84aa0f6c77483db07a645121edc255018219dc2e2863d04aa0f6c34095871dd91a0631e86770d025ba412f96e48a1314241e146818c7a0f6cac391bc87b719dc31e82550b2e0f5c11c868107b65ba477d43db8d0a5ba412f803f01221d8c3ae874d10164f1c1ed843c8d0b087c998825f25f2069c0c58b1502c63a8a340c25f266119ee23b84f08cef19dc1e98f608cef0954736463d84aa18f41e98043225519d63ad87672dad18f60218ed084ab02d412a45c5a93252aa2c8c71304be51f22a8d4ff2b3644c21a4c5511fc5095605c825485ef44647f282f7228644e484b8265069115468829095029a44ba2a6d19f235a20cc8d3425584aa3ff412a85911efa439ca698dbd232d095612a86750b2109562c8863d29a601e40218255279e17142a683d1237a0f4402090c90a3a59522a6d3cf21aa19dc8a342558b2218f426094d300f2010c2a8956f07a219348de83992c761b0412a895f0a9a0c5485d464da23e595432690ba8aa3154433d83992c761b0412a895f0cfb1dd4883467ba28e19dc86590830c9a437233bc03f219214748a745519e863d9c7a88f2f043e19dc7b283992c76154233bc41702fa0994a464675a9a640341e88fe68ce7058caac94e48cb35844172464d82c216c231ec5910c7a193432c94d30cdb0f44806466182da51aa32cd4d30c9e)))) (q (q (ReplayFast.packedGroup 6 0x51fc34285b0897f4c2c47e432b842e449425f86850a220ff41a840ef8176033478d83b7008a1b1403b842f00d61b4439b822d044e564c99b86250c465be407781b30a1257d41c8832b0cae029c19289fb06a2315a192d125064a0d44266432591fa236419f88e081df069c192820f01de066489297032d4903361db80450d8a01dc217806b0da21cdc11682272b264cdc3128623029e03349ab837d02a2537453847418a3e14748e883d122a112fe892828d07022d7c3d9875d0e8212fc04983ad1ed51d068a195291f11053e0c6820e819b013406694872d2207ca066c08b00ee10bc03586d10bfa0d44a12814f019a0e44afa47378e2e0112362c0450c120edc035804d0d8a0edc05a80450c12013403585d70c0e4ca41f483ed0176153439b85b7808a1c5c1db454d885e01ac368804d0bae562c2db84bd2bea0e2c2a681548b6f10bc0a98157128e4bcc2db473f885e0e2caf3473786a21cceb7c93368e2f01ac02680848d6b1ad488c457ba3de15ec36046cd8a020ea2350cb3116462cbc3f78b248b5716ac97c409b811206cc0cb819503163c6c19280ef224a5c0cb52809b0bfa2ca2268d1250702115c8af8f0307a646b2199d7031a350ae613791432cea0bda137c33322be0f4c7814127ae062e22077c4d1168a2d5c19a8b46818b031488c40bb885e02ec03b80ef02de396c093812d03c703040cf95e681df02ec077842f03c617e4949800706f1078e05d80ef251a011415782b900ee5cd421785d704de01ac36881e30d9a309ca4387170d421c140d98861073d1a8602282af00ee10bc03586d1184e521c38b978f0bae183c03c82b900a65cd40e086a103660e7cb0e83832dea19c406580f10066112c0e797010a862eecbc0472f9922323c64946a1808a0abc03b842f00d61b4438b80b500f20ae402997350382175c0d292f30d420c943728671019600cc0e797010df21b540b285428e2f032438846a180d61a82382c3250332064c25782e50ce2120cb0846cd84de01ac022805301de1b160ec80848a872c545c68b8b171e2e142a18b3a8c4f5c042178325034a189c35086d502ca2e345ae833516d91a86217862324860f0a313c177224a1be4938838f0135078e02280bb00ee09bc217806b0da203bc94682af05720354b9a85d70362069c3668627184e14bc0f183db05ca11ac338871d095e0c4c3628c570d411b1662b91248d6b1c5c88f46a182ca29e45938dd326be2cba2d8d11d224a446435083d11fb216c48454627885e01ac3688045057201dc02997350bfa14bc1ed846b0ce21666078802707dd0f6e2178483095a0f0c311851484df0304a8080710112011407782af017601dc029842f07b603ac4a3887104dd0f6e05d80ef07b60114a80805301e24fdc0638dd502de317a1edd50100e2022402282af00ee10bc00980c70196511c1de96e909190b1e038842f0b5655ea083d7010c5d01b64dc806d146d03be0228053020e04b4b4585d70c4e02eca81802d03e617f456982ed0bf603cc382821701de02d4035842f0bc2564c99b86250c46510c1ed839303621b1402781290d6a0b1c28f83d122890b1e38b859907a20b1c0b68f608e2f0f4488346c58d8a13ee27d977e8d8b0a343d9875d01263e5227dd77117522e9225fc0931f4612fc7ce43db8d8a0e440cc84fb07b51c1602280530cfa041a37cd119224a446c36a40ef808a041c2eb857901dd12be25796068acf10bc31197a107851426039852e827b10bc3118508820f041c09e85668deb5d7c88c4567820e175c02280530af202ec03b86eb03e607c42fe826924b6030403b842f00e20ea497c862504e60f0c09380f30ace06ca375c053005a06f494b4107820e06540604107808a041c2eb80530af202ec03b86eb0d821bd40f981f10bfa17ec92d897b008a01dc08386eb085e178436280c1034e02240cb809b07b71b541ed804f0a3a5e021edc6a507b51bd6016956c8dd7014c04580c9128e4ea236accf32cf2347c3978cee8da31ab4a6643db87b644622bcc42f2a0215e2366c0c90d150cc64f9833113851b2e85d900d237a05f45f546b7a32e1adc88f91c9072e33b235bd1c90a3e46d2358c6a10c5e0bdc66186b1075a32dc675833f1a0d1ac68ac851d22bd1a8688c911d224a3f7c2d890928cfb04b4ba0462f8c5e33c466d462f8c5e0cfc19c8ccc8c5f328c19a8cb08b3331f4648833918ed15361918676898b181c30483ed00250e165ee8cb304f233aa074c2d701d10dfe10882770c61043e087911885ef3e0c2a6913c826332a4663833119cd043e358911c81d30b2c11d96e6817710bc2eb9509008a5cd40218131052e0ae4087838b2bce131403c80bb0192032c07580e90ce21c74318825f06fe0e140d982f70252013c29784e107a245142cc8f6085ef18bc88c82f7272e2dba317c62f07a219f45b1462f8c5e426c885915307f2457a317cb6f223e0e5cb2a40bb808a04c42eb84c500d6014c05d858b839e076401983ed0c15131608785d7085e0e2c09ed5e70181043e0988297008a014c21785d72a120abc262810f025a53ea094cf59218a447a027c04f2231043e1578297285e0ae402981cf2bea076409495f70c160fb4063810f027913160988297008a0abc06083b5885e175ca84804504de031c17294470b1618ba137c0890769009613480250475) (ReplayFast.packedGroup 6 0x26c03586d1008a00942b1853f2e6a010c2eb80bb0a76020c0d6819f02de09cc11e801900a247f4345953d10c215ec0874273809a158cb9a842f0bae17843018601018a3c6c2bd86aa8177026c0658025008a10bc03586d10a7e010c2eb823d04e61cdc11683572b264cdc0778453017629c4b7c958109620c8c0aa427381163c6c47a423dad9201242f4969d1c4103be217806b0da20134042933703a2044cafa40cb8196026c0358045009a009407781ab2b9d079e026842a819703bc04d8045004a4a34035804d03ae168c14b82af019617cc2fa8045085e01ac368804d0ac65cd42eb812d03661c141ed958108d616620d9c52f0c4e06ca065c025008a026c03580ef0bae10bc02681d70b4615ec06585ff256e0de4927802726a5032e15781e5052e10bc36885d7296e54f41f683890196031cac084af0dca29c438e865883c744944fb81730df1043e083810e81c70cc407140ef804a026c022804d0ac604b421540c5885e01ac368808b16e608f204dc045004a158cb9a85d701de01dc2fa81e30af208f478d809b254601ec02297350ac617d403b823d0be617dc06081b1034a01c41d482c504ea159c3608685224a5c0cbbf409b83c6009407785f5008a158c04d82bf03ae07a416880c1011201c429183a88137078c01280ef0be610bc06080c5058e026a0f1c02501de17d403b8045085e0304038950107520b140f180cb018e0caa0f1c0c12a0201c4044805307125e5ca8181e30dd507568f7837e80330064af440ef83aa011401280c1011201c40f3824901de09cc399838884e7079c022802503aa030412480ef1e36175c217857b00e20224a8482730bfe0f1c1bc958108a20ef2139c6850de903be044842f0bae54242b1973527f6062ca7c83c72b16054c8f780ef003200b41398303254634d40848b2c84e707ac18683051a6a0424266912483cf175c060873f008a10bca8480250ac6014cb7783b50c7a0abc21541d58bae10bc0229735004a158ca848603049208f40f381d50182022403880330e6603042eb842f004a180c1d4804503aa02240f3807100661154b9a85632a12092411e82c5096e1b74108873f0c0207940ee83b50c7a11ec2c683110362095415c977d009e04a41eb83d1079a399a12ad1252e060cccbcd8d18847b022c15b420f8d0a47bc360837d18ae0c920b9c06b085e188c1ac83c2829f1a3c88c410987024492077c6770dbe0c8c108927c81b329c499b40cd999e32cc19c8cf881770e2c92640ab82de083a012c0bb008a009405580c5010603342fd81ed06023792066c025017602ac062806b266e491c0d6842f2b26188c312816f008a020c368807900ee07040d5819f026647f42368391019a3c6c176854310c25c02066c1090bae033415f865b23ba5e0c15240c58182067c2d540ab8176009402280c501b2013404180ab1e364c340d6845703561ada06cc0c5085e175ca8480bb004a0114b9a80c103c6067c3f892f904e60c2c06c92470539031621785d72a1202ec01280450c0e0fb41f480c5009a01ac0418b7302de4cdc0d681ab033e04cc05a91fd248e11b443094fd23ba29c404b8667098a1c4433b86b0818b02ec01280c1035a067c97c82730616491c26894fd2efa025e12a9126804b025c05d842f008a03bc01285fb0bf24b6c062804d045a37940f9802d00520de49ea814f069e06940a88f1b02e5053e2eb8097004a17e42fd804501de031402680bb045a37940f9802915a601ac99b842f029e0a4428184f50365053e01280970bf210bc02280ef018a08b403586d1044e01dc1d0814f09cd05ce53c8b2b165e2c845798b2701fa0bbc2d28172818b17e421780c124b6022416383a90366065c0c58290804b03bc04b842f008a009411680b5018a1b241cf40c580d64cdc23b8045009a02ec1168de5044e10bc2eb9509042e031478d808b16e615340a784950dae12c40d986770a2e08f41c08397199e0cdc65942558b363ca40b58f98847b446488e8413087a203440487b910020a242c884f0818b011402680bb045a3794217959300d6175c062860b294a55041f6854d24c20952062c045266e02ec06296f911ea0d42062c045039a181499b808b07420e9a012c09701de02ec21780450bae03046ea826924b601c43f882c3047a092401282ff01890b0e6ea87f124b653e40c584b109cd095662286b4818b3114062423d81121814366835081df025c217804501de17ec2fc81ed25260de400b802903dd03be022871701dd02ae217808b015608f407c82548157022c21785d703da12f4302942d128e0de433b815107160d04055863081df10bc2eb9509012e02ec022973501821cfc3f880d91e360b0c30281ed060603ba161c0c10112025c217837929d210bc2eb80bb008a5cd4a84873f0fe2036414ecf1b01df115cbbd40d9831653e40a884b30dae0a7416184bc819b022c03b97350bae07b434e85fd27f62b4a04bc3b700d6011402680bb019a0364042806b009a025c0e7978f266e5be401940d9817603341db806b085e03bc0d282fd254603641cf865b29ba0b74195c48d077903be05d80cd06061b1421783b70b6e025c17f82bf2b261a6c3118c57224a0e045958b27165e0eb42d2915e819b0edc0358045017610bc05a80cd1e3603bc1c981b1034a16dc96a928f266e5be419584bf06a2)) (q (ReplayFast.packedGroup 6 0xef203dc04504a20064203973500f503be02280190bae00b42039735085e182c30780772722026e04481b2805b0b7c016407ba73a01b61d480c0806701142b18019080e5cd403682df05aa4e74019406d808a158c00c9735005a01b4124939c80db0064203803383aa4f0a016c42f0bae0b8ca8082772a35006602283b7009a0064127806d2a8210bc03586d12e6a160c016846d03c6078404d8033085e1c7c0cc807b0ce2120cb44407b8bae1bf418f84ae806701341279541184e10bc03586d105ca12241de402d808a00641db806d009a093caa0842f00d61b44b9a807b00660e6cafa80f903e603bc01681892b161a2c381948681f301ac02681cf000e044c1de40ef806601ec02283b7009a10bc03586d100da00641278583184e55041cd97010a5e57d407d80b9038211b48fe840d150e2dd46988b4c806714bc019409b856a1c0c34e4033808a5cd400c83b7085e01ac368806d00f6026c2c197010065026e026824f2a82022c04d82b5039e4fec0a380c5863a06340aa409b809a093caa081f306d20d7c0168703063a1a2c0c495f4806700cc121919c8067026c03d804500da0edc06281cf00d6013421785d72b264cdcb7c80330b16188c92840c5876e011400c824f00da0134217806b0da202d403d809b03e600a411695412e6a175cac99337018a1c0c37e8671090e08a410385f90716318c36585a51a1d031630486230da9026e929807b808a0edc00c824f017201b40f6846501f214bcb80807b258e0d2ca438157021d01ee02283b700da0064232804d2e0214bc12781ef005207b494682b501725cd42eb807b0c1603140b9840d03a62e148e4407b808a01b400c824f01f20a541db804d2a82309c217806b0da20fa404d804500325c04297824f00f617e4630407b808a0edc036801908ca093c0f6842f0c1201ec06bc6232b2501eeb80852f251a02e462b807b165101ce5f88bef0e562fb2036c045076e158c0eb801904ea1af403680d7073603bc3d3842f00d61b442eb81ab03d257d45698193004e01ca077c24f085e01ac368804d0bae59fc0d581e907822b4c23681b1034a009ca1d86cf0a21035e022824f01725cd42b1804d018a14fc217806b0da2010c06b80ef03ce0a6433786692d9201242f48e212d321ff42f241e7844e10bc03586d1016a175c0f48ad3004e079c37e85f32b02120c107854f09fe0dfa0f3c1df049e0da2077c24f0bae59fc0f48ad3004e00a4934846d2876560437e871b13f601ec46740d7808a093cb9a8563009a10bc03586d10bae035c0ef822701de01dc2f9813d03d20d84ac0845d24ea33fc244927c81df0114026842f00d61b44b9a8563018a093c06b81d103be175c30686fd01de0ff422e832d06bd035e12785d72cfe07a42b58ad280db011400c81d70ac60edc13a86bd00da14bc022842f016a0e6c06b85f3049e0a940ef81e702e61f1c40941e7808a093cb8081d103be10bc1cd80b501ae06ac2f980b906ce5cd42b1804d018a07ac0f38a37146628f4474872b00f50a96022804d049e02e4b9a8563018a06ac1e09701021f103459440d7849e175c06b860c80db14bc15280450032093c0eb83b72e02158c13a86bd038217842f9810f03be07441b08a6d0daa07ac4f48a37147a1b1c03641eba84a1b8c077410f8be6011400c824f03ae0edcb80856304ea1af4b9a804d018a01ac4b581730daa07ac16e83690566043a0f5d425092a013405c97350ac603140f582b320ee3e548dd9755229d07ae12781eb06c200a419686e328490aae217806b0da205bc8fe8084854b0064139804484eb49140f041d7808a0edc00c85ff03ae093c0d88275053b077c1b4427580d6013484741e1845a0aac1ce81330621075e1db8275008a0064026806b26520fa41f6842f0da211740f092450e36560424196110a1a47f40eb81932bea0b941ce8310852f11b4680977d1a362b7c26186f685235e7468c42758a5e011400c85f504e75c04137c24f18c1090e8e483d1229d08f62eb95090c121c0c6ae420f87161c7c28a413d885e120c256850d15a6142c00f813c83d312b415d41e3a51a494c0f641d78556075c0f483a483c317d41f4842f0bae0844bc1863127b64bca0eac3a90367021c060409f9a16340465e809f15bd035ea5a837e819709bc16040bb81761354690824320c102ee03d851f0a3a0ab494881e0813747d46e7407baf2201467a08d212061006600c802581720eda00cc0cb008a026c02680250ac65cd400c92a300a217d403d80c503563c6c02297350ac601342fa80c50be617dc0359337010a5be410786b480a3006402280250ac65d3c0658045004a026c2b180192546175c2178237035602d405d8f1b0362221c1cf9357059623d406b805103aa1a14bbe912481af175c21782370ac65cd4301827701ae1844a1240ef885e01ac368804d16e600cc1699424817701340458b7301dd0066065809b004a02ec00c410f87121404a1240bb808a077c035804d0d32021200cc0cb013601ac022804d004a158cb9a80190bee17d42f980c51e36580c05d81eb021e00a40d6942503c60bb462240bb885e0134b0197350ac617d406285f300d60744ac993370c465be405d410f8be617d42fb8077085e1b4402285632e6a175c18881eb036600a438283db07de560205dc03313f60c9200cc0cb085e) (q (ReplayFast.packedGroup 6 0x10e61891c8803702ac09e8d2120ad001e00d80b5000e010cb314033820a459428d91668037019431a85d700de10cc00d8237008a010c00380fb0066033cae2839f060a5dda067c6350bae10cca84823725be157c0ac824f067a08f41f4814d03da535c0fa8485019e064c28681af022901be03280450c6a0544118806f2eed06761c194b482e749140f1415d8d521aba0acc55f09010486216812082af104423a40f58f8e03d20a6c2fd03ed052e20a95be824f01dc2f5410785d2356a037c01b1202006c02280650abe18d42eb833d0c0e0f9401995c500de08c42e3406f8036175c02280650c6a157c30383e50066010c00380fb067a0fa411b950923de01bc0fa83172cca0d22037c04500ca18d42af801b067a175c30383e5006657142e3401b808a01940a8801b0abe18d411885c7008a01942af85d70c6a101c093860680370114032855f0c6a054411885c700ca01142af863502a208c49ec804d2abe010c00380fb0bae055c00d82a723de181c1f49421097a07c40de84fd061e06b48fe845d0e22041c037401b808a01940a8855f0036049e118825680df01bc093401b808a001c032855f0c6a175c30383e5042251f41bf92f313ae0534166804500ca157c2eb86350c0e0fa4021800702a2557c0ab8231009a5084b7b96832e0214bc25e801b0c5e05640a541578abe18d412781470679054602280652abe03020a6c2cd05ba10cc1f4820f091e1afa0a5cf5322323f6c882911d008218ca0a3d421243e08bc0f6413d8156058c690902482271994949410f80824322082c51f0a3a45f207dd6c91c0901be7a9908d02c6444a034c069035601ba07ccf6d0a3e3dc2077c04d035653ea034c04d045a074403495f481c74a34929924709f903366f38e0707a2384a016c0d7097a00b2039c4fb00e6033406e811101c63ce4785817d1e6103a667c8b710676333a071c16d07a2459206ecf5d02da44b206bc4bd2a05033606683d1029d0336896904502d64412055cf711e42057c79840899896522c009407b872e0332037c04d29f6021417e938080db46147bd91350ffa4172032c007008615442d740519112013c1e88f5d212a05848824049a2de44d41e8918c805b054478d40199eea45fc8c3913110664452009c0dd2209001e022800700261e9c217858126761b4c31a85d7252a54242af9735003204840fa85c128421a24aa48d9b0ce1006631a842f0bae160494a94b52675004e3d380070c6a175c022855f085e160499d92952a12557ca6997350026048438d81f50b825084aa483c309061ae403780c08027001c31a85d7008a157c30383ed297210bc2c0933b085e160494a87250cce195c170842f0b024a54038806f078654d453882d106a25baa003c043003213040168013073202240288707000e5b2402485e91b725e941ec9118800f175c2178013005a01ac368801900a21bec38080452e6a19c424184a5080e0e64013943b09a604f4107850d2c2213cc8fe81932e860b940d280070621014600c8407262a004e022802d009a0064260801305b20b5416b96c900ca2dcc7128db91b2a5e940ce82770295004e217802d00d61b4402280192e6a004c02887010df64e74338806b080e06c426b844b0779014600c8013080e09fc2eb8019008a12a4217802d00d61b442539581002613042ae8d452e6a4e7405a80b90362069426c89df08d21ad405584fb00a20be4039806d048255ba036c6150b723c32009c42f005a01ac368801900da1c0402297350df619c40098029004e01ec02680d70be617ec0f981ef05fe119c6f240d7805a0064036804500f6004c2609261010e02240268079080e010c2eb84f301ae03a430580e3035a1c5c0ec823f01f203bc7d340f991ea0e5c4d88337139903be8eb901d0c9a46b2074c019008a00b402684f301ae1304930806b0c02038c0d695cf1889038e0448a2d0155035e0139125145a134c0d68a0f117223d407880db207d01b6009807b0032101c2eb806d0c0e035c89280890032130405540d7808a13cc016842f01ae27ea036c0450ac6004c03d8019098210bc2eb86bb00da07942fb857b14c2038c892406d808a158c35d802d0032101ca5b842f00da077cac9862313f644944bf8963067e256a036c0e900da44944bf8963066a257a036c9fb0c5201b2074c7ed00d9004e022802d085e01ac3688019080e175cb9a939115a612a425395810c1e4e7403d84c1002603641a84013880e12a403586d1094e560430782ed0386178407486b501de004c082841a81df1a7426784690d4a18bc028c0ef00a205840ae8f2a81df026c30a8f7c81d312a403586d1094e560407c86c28157404c860814d2385026e28e914707a246f203dc42f005a01ac36880450032101cb9a85d7049e157438392c30ac64e749e1842f00d60da426e82b303be49941e1862500db258c49a828312ad00b600c802d01360e62019c23706fd00b60368033008a0b5416e80ef04a200b432d80fa805b00b403d406d808a00cc07782510032175c2ae84c100da0b2c16b80772d9235dc07487cb04764464714861508ad01b6022803301de094400c80ab04d201b425380fb891a554c060406d808a0944203806c8157011401980ef0032175c128802d080e10bc03d87010c0e03e4a1780ab01825d8c1df40f98cb60b44158848d2a92) (ReplayFast.packedGroup 6 0x1c1c20380c1000e4b340248013046208b404180811bca02241a781b1034a4d5cae880ff05ba0aa41a8979501a6113c26b40898e0e070403984d3034e1ad456083970709004e01680492eee00b402480030182001c9668013036206ac96382a90c0213f2027cb8919ae0cdc65e4013805a01240038003259a01cc0d6800700064b34016804900e6134c00981a70e0e09ec0608079009e1ad411a839719ee307456a8cf519d6169c07e80db030501ce23c80730e7a1cd469b407388f233ec3988cf6809f00b400187070c02013a033d7412b35013e15186b48093000c38380c10606010c118927e80871a9c060804d0006001c021855f028e07c42f88029037e01cc9fc40438e021aea016c0c10006001c021834f036206940d5802d1296012403380890462084c1a792cd0cca1b5c8ef804f0e822e2468c8d150b3e04a2044c887000e012402680890abe5d042e080d702261652044d701110e001c966808901ae4a4c332858f23c204a45c4406783560acc1e0806707361954079404982ea16d404b402d808606ac0d281b100060d3c0e092c700924b64016935705ba11bcb80848d013d00b696389012e0202ec0168b888177001c96680898c020aa2024c00700064b3402181b1049e0e7496380c1272a4b741544043818201340038003259a022409680490086025e344870d243e1aeca10822f0abe493caa34049849e1bf4024857e8113001c00192cd008603040268003000e1a24044855f0462051c12797690c0a0c0c38681f10dae00a41a9807380e610e2044c82b000501ce9869740809f06c40d28155009e5c12032cb9f0e622e8a024c2b32d32540c079968b065a113c16f9580808b468c28d91a880875c0429784788037147c28e915080272e7c0fd8b708007000ca5c8251000e004c03280488027001c001855f0086101c303975707f652e41288045067a0304118801b00e609fc1cb8d35080e181c67c8cfb0e5a33b40d694210026035c25e82cf2c25010e00194b9000e094419e80970086012403987e52c2a09ec0d881a5011200641338c9d191a327c5e286f1094102261e28105087a2e2468d880b0112037204bc0032972094419e800700ca025c024c04901573dec7fd91912c5a44d204bc0730fca09ec1cb80970032099c6424019a2da00648a04097872e09ec1e28105087a321467c880b0ffe0226378875d2a523dc2039d119078a44147a991172c5a3f6a032c003008752e4128855f008a030400dc06b09ee013411880852eee04cc94f91dc8007509c00184070036010c070827f080e0fec25484a72b02181a021c04300a3001c121806e80930f147c490070d66450a021c0030036022420380071a6a30ecbab86070e4e0b34a3887290d6a004e09880e88007509c00180430036004a019cba1173d00667c386b32009004e0d880c1034a495c003961504aa012427d80650222025c0a783c5006601ca001c043024a0144021801b000e02ac39397570e420b6c16686570dba164c35e80c1000e10e42f0804914c20d4c3018d250026006400182f68157030402180ab0113030492280e2802744641e2801280a3010c00d80c102e6182400385e1018e014406f8c4b28c202aa028c043003603040b980070c1256442b1855b0bc202ec3938729071e0b340248089057e11340288003009e1a82028c0510031031e0638012811317846258089018f000c88c40bb808603040b980ab9a6a012600385e10092000c037d1b1200e3e24b1691428087509c00d8043018201bc022800704f601ac92b961501564d5c16e9593077a500c8ef40ab8362095403c81c12e02150c055810902920592055c1b1052101be00d80430156221c060804d000e495cb0a856303ba07949f397010a5e09540d5842b052e0e0403740ab8182001c00d8043258a182444393e72b2501be5cc91c880cb13ec02797810a3a0a42021c01b008603040558065044e07340228007009a01acac983bd0a72181c1f683a680cb0134b80800700ca01ba055c00700860304032804d00360774b80806f8a5e3f040358085025a04245c4406d850e1b04034c08b06a50196922804524a64a34026806b03e2083435d86c30786196c2be404587ca0fca021d7010a5e318200dc24f2a7a011400d865f0d4e1aa4032840725865a3426d94bd008615940d78ece80cb509c2f080c1019a000c6f78d790d66365a00dc045284e093c3048563000e006c20392c32d1a30ec1ff941113be010c1cd80690181010e1278609000e56441b48d3503be010a00dc045284e093c304853f018201941cd81ab00da57d4033801b00920db434f4067818e10da00dc0650736093ca138045018201b4afa800704f6013430481d100ce077c2b1974f0736001cb0a860906ce0cb433393cb0362006a036c065073a509c060839b01dd006e00385e12efa006c05d855300061cbc7ff826d234501961278609053a093ca1380450182001c30485630a7e178403282cd0d7a01b403789311a6901be055804880db04b4b224065849e509c02280c10c1214fc00385e10e4e019469a806f078201b4055c0030d3d01be0d6827280cb093c30485630d750116a13824f258a396c12786090ac654f4022840725865a341ff94110bb6136c2278065073a0e6c0d48153285e0cb41c4836680cb0da41c4806b01810116b80852f04dd))))) (q (q (q (ReplayFast.packedGroup 6 0x11a024c0b11f01011eabb921722a1011602080910ec61d743dc885d1016470420a85d104ce0f9cab24013808e012402280130e2a006c003961f268655ac068946100fe3664383856f297a11c434b868d2d8e0d3469a4047808a004c38a8007008e01fe88c839704ce01fc3f180ae808f004c0248045080e011c1d1841f0e2a001c133808900a202ec24f824f210d01260248013008a006c0588f7f1ebe125c1d18088815f33ec44382672c36327a044c41f051d01260248044808f44dc009c01b000e004c02387270fc602d40ca92f92cc9011e00980450a3a1c5400d8d1d008e02d4b32407bab723d12023c51d00e210c4abd825f2aca10c4038851d083e1c5440688092afa2174400857127460f0c1f0867a8027011428e841f0036001c0098407008e1c9c39497572c2a4b343f18c3b059a065430392f9078a0224a38807b22090226058824f1eba203c86840478026011400d80b5008e02c473380498ba2099c28291fe808f147438a8d1d00f206c40d381ad19f62fec5778ba3072e03f402387070de9011e38a8d391a6a508409f8cc88027011420f801b000e004c39387e3032a4be41e2912d242e202c05880468027004c02240478a0a3d72022c081000e006c28e8413008a02c47c980412d4101160588f69087a202c3ae933f016a3b2a00dc01b008a389400190eb000e46a40238f8101725b7c77040478036011400391a9200258b489d404580360114023871504ce001c0249119072e01fc3f180af19f501fe64f96151909012600380cc808f011400d80071c5a450400190f1000e4014210804722320e5c05c8ee500ae08741424047808e001c802842107461d5c05c906900fe3b92022c01b008a1c5420f8049018e0222069c2fb01cd033ea55923b1485031e1338050813f1c5403940518ba20144adc4089811236540018fcc81130224b168f468113000cb168d768093011420f8715003617a47f2800300e6434a022c01b000e38b48a090051f0e000c020842121e252ac3ad8767008a012488c94ab0eb61d9c3b1874d036e099402d82450152191c859404988420104003826510f2506c2e485ef21650116003914129561d6c3b387630e9a468c02284972eaa41a421081b704ca0914a0d80a9062616a4859401b800e5b24001801b0092022405c80cf223a027c0638feb07a63a02063c26d018e0f4c7588a431b761eca063d0d9038e3b1a04fd15b07a63bfa044c0492d92000c00391c1011240540638fd28113001cb648003003601248e080890172105404f921707a63bd204fc80b10121ea43b393bb2b723ac2044c41522a24364015c02b242d012600d96c9000614742098049013e02e4067808901a60e5c175843c81a73f1cb6f8e78819f102c38382530eae18aca9e86090bb6136c24982c8813f012438a801b2d92000c003809f019a104c28e843d101620343d487b9019e0e5cb0240cfab723f1a04fc7150826147413683c5019a033c21e880d10121ee442e87671002362c30e946d24521a8c29983e1030205fc03084f107a215dc42388491036027a067c26d08260bc48849579101202e43b393bb1d6d03362058253017730ec637402f805e55e2024c01b2d92000c00380b900923fbc1e98e848093001c05c80492cce02e42098ecb00ae110a024d0db07a63aca00dc0491f1a5b24001801b0092001c8e080bb0a4e3f4a05dc415000e09b405d94ab101e1d8c3dc8a4305165c0c39d870704f6327205dd62d21b102669c3952880935b2400180070a3a104c02483f7000e5b2400180491e92104c28e843d0107141440540498826147402480990a3a3e4c01fc03f219101267a790db021e3f5200dd6c90006001c00d80490106105405d80cd1e26405428f880e819b58b47cb80c7805630da05dcf4d2c5a3f4a041d0ff1f42474c277901a8093012400d96c90006020c053c4130a3a0fda04fc3c508fe1944ade87d280935b24001801b01060e8c04f80491fa1027eb6480030036020c044c4130a3a09b421e880d10ba0222041c4130a3a001c87c80830133203c78b4083800e3e4c02384f880375b240018007003655dc21e880b0eba020c7b294ab21b1020e00d80072d92000c0419577087a203442e80070ffe02262e893a281073da47f7915709de436a040c007233501ce2e88271276e01463d7861c809f147c33040138a3a004a024c5d109bd004e38a852f1a39000ea138013000603040268007009208c403783c501565d0498697768093004c0284043965a312419b8c50805b2a345828b7704f22d4a009c0c1009a001c001802d080e1bec3838701002604b4b4b8049046202041ae9261008606c40709581281e1ad404c809f009d010e001802d0e0e0304009812d009202041ae92610462001c1168043009a5a5c380840704f64b34039808909a6069c0ec81df01e257dc1c893e3281e29c48f583bb17050126016801300860304026812d2d2e000c38087070df612e400392cd009206c40d2888701c25044ac0867101ae583cbbb81bf01fe04b406a804d0b2601ac1d38b9301d6020c04fc09b1efa3ff404bd19b2c5a44da041cd011a1e2fac68e8adf1a161a0c07e8816809300b40098043018201340968003000e4b3403984d3083603c2021c0c1009a04b4b4b80030e021bec35394112b0219c4b0780a72842010a009c003005a) (ReplayFast.packedGroup 6 0x3e4c2c2939b006247f4b569740830311f420b80b501950016327800529a6402407dc0892371000e8ce800301f6452c7c883c5016a024c2cb9177201e10b4b16816681f7467405a8f95229e0f1403c83d10302595407d901283030f440bfc165201905d61e281651fe105ceaeb8f5c803b592400e4167ab26472c2c091c482cb105c5254159a1d2058c8434155a0be117c89b4151800245020a6c00700310496252818f2e224ac408693ea81b746848b28fff083a036a04bd1af22de3e2436d9006800702e40014005878a45c2001cf95016a025c002800702a205540028007029a001420987e10746165c1e296c9000e000c80991cf1c9643ec13694ab101e47343b1875b043608643dc885d0ece0a2ca36836f09ca13ac0bf812482a3025c002800702a205567f38153800245320a8c3d12391051e096804b028d053e1e2917320164704073974104da568c87a414da01600048e04147ae365a2c0c6818918bd04fe0009008827b104c28c880f0b8904ce1e891c6812f02d404b8004800309b421185d10a0a21e43b48000826305dcb8d40979ffa001c04b41258fa61f3c30f88490b9d046e3e68533108a15da08ac267244d044e41a9528821f15c4b7840f38f7221743b3806481bb293c7f340cb94963f9a002d14f233a0014aa8800504d6403c002919d012602e408894d31f2258b48e54005a33a043c00280af87a601c61358e7c800b043c00280f308124674038826b0226569489280cb2cee02bc28b8a4e815f104c1d180af07a6357c6b18f0506520dc4b0480dd1d4d044e8ce810f078a044c2cb811507a6595208ac11507a63ad208ac3d31abe00c47824113847215a4b248c2b07a61922087c0b901e504267e79453202103ce079826b202504161e28f0a81f702248e740f3a33a03a47ca40ef81ce55ba074c0411b4d039e118974081c7152c3fd94728073396442580092bf900762b4825d18cd0016002914b000a00748db4001800248a200ec039000a554405c807100720014071811100d6013428c83d1238a08c4042812d035a11b400e8d0081c7001403880392a66024ca69810f1f21024e1e891c480734664002c0e3228a00e4038809301c6001405895791016213424b84131d7651bc6b28977049a3f6201cc0710126038c00295791016203442687990f521ee407380b9016239ec7e48039043a06dc6b2926d051a539c0e28fd90dce0e4c189829f06c5039e0498ebb00e1038e071826b012601c400280b920120f4c0798a4e81c7024c03884970746104caf09578812744dc0499192819b09ac7fe409384d63ff403883a30842125c2e68265277a002410a4049874601249dd408387765414041400b84f63222002c071000a002c04980cd01c2104c1e2912d1d7e146407d40938016001403880cd012603861e28f5c8127104c1e2912d0a32125cabc957f101e5a84074880b208a434401a91050eba04b4159968b0126058c84a40cd801601c4002826b019a0e8c1e28f710a320422066c41300820f1408296a080170014038800b04d6039c005807104d60332005c0e3000a01c47af9129083202d45258fe4800b002c7c5800b000a09ac07080710a32080a005c00501de0384038841307a20104a9496a10ec61d6c28c87b910ba1d9c135800b201246e47198e3500c9002ea698a4b202d001607780e100e200147b19579101202d40058f08800b03bc07080710826001405a8a4b1fd103beb8a80e100e2044c7b195791016125c28c841328de03bc517411380e20384002914481c301c408980e081c701c408980cd01c639aa089c26b226d04461e29176821f104c28c9579101e202c282910082130f142e68a4f09be3fca082c51922e100162098519092e55e4b50880b000a51ba07fc3c51edd03ee01b96a081e7146477440ef8f5251bc00894670182069c9d8400b892e173410a800b2cb1038e786805701c503ae132811a81d305b4ac282bc81cf3c347b6806301c73dfc10a8f0c81b7036c7bf40e1819a3df206fc0570429037637392b081b7292c7ff40d19c3238747fe8065233503367fe80bb8842292a038d19500e20f448a3407180e246f2057c42f0b0205bc9e295050b42123422594a0812b4704044900a80e301c405c807e810729c44cc407180fe46fc8ca8071016a020c805408983b6085c0444083a9a6020c11891c11f1a02261368cfd0a7e170c2b8881110b2217c3ae87712511020e87a91c104da3e34a558cfd03b61d8c29f821710ba15cc2e1407180e24652018c54b006101feb30914680e30f148b940658b9609b42118cfd03b648a444091db28da56f430d81fd25fe017c1bd93e080931dc433140458b9a49b413295ff265900ce133850526a100b604a944d0eb5006ebab87210dba0d4a009c0070036004c02280711c4e44ec02484ab0162062c9a1956b2b163e04831831328c2010403f911d072e059c5b88345110e0df41cf964106120a841838065006600b42698b888093012485780072352010403f911d02c202543b1874d2c6d01fe383807f016a3b8203fc0072352099c98f96df234e0cf487540718026006c03880b11eca0f4c05a8e7080e3004c00d800700e202d4b304071878a55dc8ad912f0a0a01c421888592c19011600991950036004c02280b11f19011e20a804e808b006c0038013008a456c0588f650106)) (q (ReplayFast.packedGroup 6 0x374404d8fd0819b036c096804b0006033403580e701de21942d995932ca210b4538940c819b01141e29111022203fc0b686f32b76033426440db808a193c02280f7012655bc0b6932b07c2036a07bc3d1223d036e37980db099620943b295bb2add036eab780cd875a524a040d41702e203c2022c0b9016a03347af8fe5010203347f28f5f2272467489f86ed0089033605a80cc81a31c5406340cd9efa03340688003233a0314079800704f6157ca94923b01b503ce003826704ca401206dc28b072e4464127858308da0f8c61c40d1819a001ca9487630e9a034406d80cc81df012c33e40db800e58b48cd40d19f9a56e480240cd8006031432094d301b646648ce80410dda04e2062c645000e190a04dc76301e61d6a040c00702a100766de90d2802754a43ad87670ec621743dc80d12331002ea9487630f7256a2002d0df1f9a066c8784003801601ac00280070006004c05a842d0da2007404080b904f6026c8a68fe700023d8204dd3cf0136404478780951fb9026e21684a50a524f3c20396c9013209b44ce847306a61764100848306d502667c9807b224502261cb8098810302e4001801d0016001405a80070102022413d809b018a3c247b182f5186d03167878f8b04da013428f8c8d035a03ba04dc003000a001c05a800b003a020404d80011fd214144058c36813700740028007000602d4005808904f60204b168267006630fc1cb824f1fb9022604080891f1630dc40587a90801022620a80b50002402428f880f1f9d020605a9011016a02047c98417009a0624073812d237256d483a4081a0223e4c87c84ef2371007605c80b5003a3df40008ffc803b0204002400b800a001c00180130016007405c93cf016a0f140448f0b1ff23f6c04ac3970065022605c8089000203fa004c3c5017205cc1368417078a5b6c21e80952d5e02443b1875b0f721e7442e8767051656f49148397072a1cd4004806100be43348828ddd1bbe187c30e921d023502561e2804b025a02148704089878a02e49e78f79222e44cc03dc39704ca026200ec003000a004c00593cf22320e5c05c80b5000e007478680332009007600180050026002c9e79119072e02e405a814d04da01ec00e912880f7476cb0b876e803b02647b6400b8006002c00280b5000e0f1405c801d00f63f8c7858ff31ff2010428f8415009e51acabf8fdb02c63ec42ba8fb880f70014003800300160f1405c801d1ede105c00083c52266460c020851f009e51acabf911702c6416c2ba90a6803b002c1e28003000a02d4003801d1e163f2c7f98ff90063147c018401d80160f140018005000e105c00e8f711ef2485c40587a900f500761e280010039019620b83c50a3e55fc2779034803b43942779182801702d47fe8005001602e4003801d1ebe3db47c39599083a476c118855f0ede21749dc95ca803b02e405a80010299002e05c8f7d000a000c0098007016a02e47fe919b04da0074236806502aa002a00ecffd13aa466c7be801d0eb61d9c8ed916280cb44e48b2819b2345007607b94ab02b1001605c8005229600140328f91012609ac80783c522ee534c00091ca800b001400e8f6080631054407401d800a11f40b28064800b0074032800304d60014aeb80891e1e534c60183a30062013407381ad033e3e4c04a826d0b9610b40c195930ae220449b5885f092a1dc428880c528da51841c681451e6902567c98f8d04da1c5428e973a8063534c6bd8f4900623e4a044c065000a55ba021cf4b1f363604018400584d6007403280030082049491e804302ea01aca698095085a0224026823101ce06b40cf81ab000a044c9a5853f28c248342e3942106c50226a9487630a26042402090c9011203ec28b819521f1010e03283d104d605fa00ec01d1ec201940c0801d80ca0074001826b01363d541e2800304d6026c1cb86ef019a010c02695d701ce06ac9b440438dde0e5c12e804318da31540868901033a06c415440cd80061c3c67c8c6d035606c412e95151a36039c07c409b81d206a47ee401d84d60194001801d009a55bc1e88041024a54a43b185130f72193c80683c52192447c8ba8e3901360e5cb38828d0312085c066404384ba31b462a891510de010a0d4d5290ec6144ca774125808242f2091c1690dda4eb4091876107c2594a032c0b900ca4662066d63b0555019603280cd226d01967be81250006011437386ed0352019489c9047291e1d8c3dc874d04ca292c924828b08420c4c1c9873b22760d8c29494211f810196374832f00f254a43b1875b0a261ee43a6876704ca173436d9267242a513cad49249048e0a2cade853f00ca085c0fc8225001206d439c804d03e21e8405194210faa0c6c5cf40658eb61d9c3b1885d0f7201920d4c0450dce049489b95290ec61ee43a6826524920a2c189839306ca19e41b140659b8e372c876806521e1069ea94875f0fee1d8c3ce804b28e611642dd4125834e3df2086c5290956063cae8810d29a610b4b5f410d831e5744b8884ab0a52049408686d92d3e14320d3c00322321bbc02241958a96044a0a2c1451901064e36d9128800702e4001418d878a44aa001c00303173e5400380b5202600048e7418982664532042c26d295649043ad82170ece021402a9228830703fc035842d0da235ec6be83d11f1e13dca6983bf0912) (q (ReplayFast.packedGroup 6 0x452c0038f68801702d400480050016004c00e8fc90a4e3fba00ec009000a00ac00580130ffe105c00e80012db6436c8b0843d019e147488693cf22b5007600180050012002c3208013800e534c8a585cd02ca3fb4a4a8fc88017002400290d31bd237b400e8fe529a639741329141042e086c2e893b7084601cc38c93f101de1ea408a837b208e216402f8dcd2286056c9d197328013001405c80b500163d2405c80b50012011c60180131e2e174413395b91ae61ea42b888592b263c649d1842d1e25004e05a80b90012011c60183a304ca004cadc8d7300a258a417a8719247215c4ab284e50f62564c145842d0e6a3e8a009c0b91f2500267a38f0d2daa3e140038f87084635cc2b89593085a0022005c00b008201e400980310b2e1f8401f80910ec61d7442e880b00ca3f547eb84150066359c2ab4065808202443ad87670ec61ee420b82652c5a56a4ac1828b2b7a375c881806100be0e54af9403f802652ac3b1874d2b72404400594ab0ec61d34adc8065002600ac05c803f009e4f3c04c818a80cf0fc492f84f680cb004c022c641000500c6009800b00ce010404887630e9a56e40c4401380160014a69806729a6001c0228092801702d4002802b017200c4009806f00ca149c0db87e100824014717800b0122099410d87630eb6033c3dc874d0ece446414593c7048a26f49e783950baa37348d487d928364c12032cfcd2c5a43c2018c0410762001ca69803121de53c48764031808a46ac0669330800b02e40028065000a02d401883c500873f8c20b8a4b0002452c003913280633f9489484e921a5001605a800480133d1c7c08f8701a23e22002c005005602e40188043000e300c00493cf078a3c2c7a28f7b1ef2027c7b9407b8e2a0142004c0b90011010e1e28f0b1e8a5b547bb4031800a02e47868f471eda018cb6a841d1f0a001c08a8f86800b02d401580b9000a01ec1e2803100864f3c04b8fcb0002439204bc157078a52ac40780ab0ec614743a695b92311010e018802b01720014021807a806300ac05c800500f6001c018811080f7010404b807b000e4f3c00c806f0fca099cb1680510e2a400204bcfcd0bbe437a03dc041008a400c2ef916a808b0104af24005800a011402080910ec6144c1e2800700f63f2c6d390e280f701ecaf5912080f757ac7fb807b231d001605c9119012e00640028267019e01ba04bc007012e010404887630a261ee452194ef019b0994801406581c23d7a00ecfe5003a44f2004c10501720f147bc80091ef5013e29e91ce808b0f147f8966b00124c72021c3c500820244021917918ca54ca021cdc51b823f2c871809b21c900c605c81752bad00ae05c80b500563d840158fe7006200ac0a9403180563f9c0158007008a05948a5402b80563e2c018802b008500c60188041008a0f14015800729a63fcc6d39180808704fc8dc40318056193c022402b80860114018804f000e00ac026956f04f603fc07381ad08da3c947878f9508be099428f8c86805700c4022804f000e300c7ca8f4900563e4a027c0030c8200c402280ff008f534cab7403180860114023804f000e00c4032804d0462039c0d5827b08da03348088fb520261054ada40cd819a05a422f8b6b16260a0c59b40cdac5a41d2032c04f000e0114021818b0a3e0194066845f04110336085880f1f59019620b957f207213bc83b4031809e001c02283c500860e8c03c8031038201947d88ff902d210542714065800e0f1420b80652afe147c0c54065ac5a416a018c04f000e01141e28043006201940c5404f808e000c027804502ea0442027d4d30c81011e0228047000e19b4025c3d12c5a471a023c0450cda013c0224043808a0f140218003010a45c4096804b00d6011a042c0c50005019e1e890f6808704b402580450006010c07f806b00ce011e07785b3008d019e02280432add011eac99651085a4a74538867f01e1010e02283c5008604b40018041008e001c03380cd010a035c7f84085825a012c077822b0b66021206bd17b09de4382066c003025a019c003804b01ed019e2da80c480633fec7fc80311f95011e021812d0096011400180470c7e019c15982310856158406b4067800618fc020812d0096019c077963f04560216ac99651085a1ab40a781470279019e1e28111034e4382023c045008e19b4027c04107a2369c8e24047878a01e42cb94d32caa04940884043808e3e2c0239009008a0f140238043000e04b4025804f0292019c073917080cf001c033404fa1e602148dc40478086001c022800301f2011c7878c03078a04b402583a3009e039c0a490a31ae235d47a983291ef1013e601804f01fe03bc10b85b32b2610b406d880d0f720332027c12d0096118411980ef2bad011e02180f9000e04b40258045008e013c8088fcf0062404a023c3c5000e039c023917a809f105c020818b09de013c86740f9808a55bc0228043000e04b402580f7029219b4033c3d10312019c094821707b903de09983d10cda021487b40cd85120a340668f07072e3c62066c26d019a3d6a06dd2172af23e8a066cf3f1f4216747d440478a3e010486483c51fb6011c7fc4043825a012c0228003078a036c066917129a6039c077825d0b6616f48db959318d2103c2168043008254a4b5087630a6203dc30b404380863c4207bc54b0a62) (ReplayFast.packedGroup 6 0x50bc29b93350765032e7368f6107923dba021c0431cd9002e00583e2818b002c29040c18016353205ac00b223102be00590aa8157002c71140a78016387a04fc00b0a49026e00591988133002c8d240978016465204ac00b1dc1024e0058ec08113002c89b40878016417a042c00b233501fe005919c80fb002c70c407380163872038c00b232d01be005916280db002c873406b80163b9a033c00b1db901960058eaa80b3002c7fe4025804a015605e80251f1e02fc7b083d51cd90096012800e80a310b425283528073002c8c9400f9efa002e005843b0005002e007800b1d85006613280392429002eac480190015007619a926c803302c400e8051001e00648a7851d01b9014621d807e803b00740054043838e3d2200ec051003a010c00c85e125d6021c216840929a20ecc98a4051801e451402a841700ae02c4007801901ba5b5c028920880ab02c402a401d8162007410e866b00ab003c7f3401d801e4352005c00f031a003c7b08019001e0074005404f80fa0a2200ec01d001e561c8a64019878a013c00c8ed0809f0064021c43b2a6100be2588352803300640078ec28033003c00c802f284e452a017c43b0182003c8a5843b000e003c8a6801d801e1054b788f610ae200dc6a54019801e452c007843b000e4534b6f90d4801f10ec007802f00860f4c00e400f803201540278409010e0ddc2e4802f07a6003ca68845906aa00fc9758eac809f00bc027804280ab0f4c77483d10032010c017841708765994bbd887f00aa293c904958300a312ec251404f81d2156200cc3d300323bc2022c02101b100660218019005e0f4c21d801d80fe143c5274019805e0f4c00e80450812534498a86e70d26010c1e2804f13aa5c4401080311a920062027c043003a0114a688459005e172c1aa83d3082a0e8c74f8d4f1aa63ab497583291d710116021804509220c4c0c784b104da00bc21d9665085a052c026c7a924910116021826d005e172c1e98415074610ecb328ee91d3e10b424c94912c661da42b886192a4d010e007843b015d00be0079550803b0f4c736962d001e10ec038401986e25822007c00f07a60072007c019009a003c0178043009a1054007802f008a4bac1e983a3009e01642e88267082a0e8c24f9629040a39dc3b8941a809f10ec00396c9001e0134019965e808b0134007802f25d60f4c7568415021e35ca017c04d284e10541e983a3009e00bc022805100ca39e2022c045264e3ad2032c267082a0e8c17880511d0d016673a8e9700a3099cb14805109da1c62017c04f009a003ca13843b000e5b2401983d3223a3a04758826d1e02290c3d987a9276d003e1e98ee9001e00bcb2f404f81620132007c3d31dd2003c026896f04a64c6ca058015284e02c43ab842d07a610ec003846d1d1e3a7c73e845f02be09b41df8b372576570a022c2f51ced003e02683d31dd23ae40078e8f08be05ac0228ef2801f0f4c21d800713aa509c007404d809a00661e98018809b15641e9804d2c5a39f2026c415008248dcb784033880e021c21684a506a61764239852904024ce4019404b9e4a117c7c5404789561112022cc3726f210fa018c42d0061003e21d96671d3e3ab420a800e808712ac24995b6807f102498a94d1010e10cc1d940338906045a018d2650779006e2e8801a8057063cae8401d878a3b4200dc2712745006621d80071de1004e19386e100d9003e24c85d104961d3400787d08013026ca4740058932058ca7994e4800702d40048005005602e40428013078a000c0218f5c8007013400194d3007d004e05c80091ebe3f940a880091fca02e47af8085000e534c0c9914a80173f9c20b80ca80130024002804d0056000c0058019003600c4a6980e7025606b400e85ad002500c605c80fe8037000c01980b92bad00660058009017255ba005c64b001302d402083a3000a01340e0802b000601e4004800b0032006c018803f81ce04ac0d6801d0b5a004c019c231009a039c0d6812b003a16b407780b911ba07b412d84070bf64c5426c806709b500c61e28ff9082a00cc2828d4b0ba2024413387b31016216430e87630eb60a24ade95650e6a1d343e780590502535200dc0190cda002200cc00b00120014026802b0172000c00c82310036039c077812b035a00742d680310027190420380128063010446e81ed04b6432420385fb262a0004027401d80d6564cb28867f2749006e2cb81c104ca0f14020807901221d8c3ad87b90ece0a2414595bd2a26549c1b7806100be08943d08e0d1c121f2200cc00b00960022005c009078a001c005866d29a605d47fb400b8012001c020800b29a6369c088400b8082001c1e88613001610bc6d38166801705948c54009800a00ac05c8003001209ec005900504ce031402284070abe01bc04a9119049e1c1c9e78957283a400400d87151885002e0048005009a00ac05c800b010a039c0d68045080e03cc2af806f01124464009c24f0e0e47da005c009017258b400c400980060024a6980c480133ff43599162800b02e4002800900163d0c05a80b91ad235b47af83b11e12105c13280131ece534c7b485d12b7235cc02887190526380c3d592390ae207f41bd805f042e086c3cd87b12b261f243e680ef051610b43f388451e3e3d9497f80a703925312009cf0904ca06dc10f83432dba)))) (q (q (ReplayFast.packedGroup 6 0x1d9c7688131015100d6002806900c6011c02180c9011610a4050914b0bae10141a985df006a00dc040812d1d8502863598042808f14b42018d99008e03ec7214043808601a2031c00513aa018c05080bb22e5028620e8a4b00c7001403480bd1afe35f40238f8b1ede018c4ea82151f19010e05e8042808f10a402340698112000cb32405d820e01fa01fc6ed2bc64f2201dd1f9013d00861d193b2800b00840038095080a03fc01d80050042175c0038429080a41248a38421007e47ec84c80dd228a19d49d6403f800a008407c8f60807700140108007017e3b0a002c021000a001c202809501fd001602e803b00ae008400384050852175c002806920de0284836827d2052022c1a983c920aa039c01f40a1800a00842eb80070852101402e806920de108402b80dd205205f42834069800a008407c8f24800b01740108007080a10a42eb80a10146029c8d9845f0046001424a80692171029e0538079012a175c1ea966d028646d2051c021000e10a404a80ca8143017401080f9000e02542eb809d07923dbc1ea80e11f1d0176010800700ba02fc747405d8042001c202809501fe008402e80a101463ba477580a7892e008e22f802329e9028e01080bf000d028600384050852175c06e80bf1a42538c3ad87811d3e5024775405d8042001c05e8007008b02fc7364005800a008e28b80b8804300848a5802300420424022933f0ec61ee402e9149044656a202ec0890a56027436d80e922550116010805d0111008e01091470842008c5258f60804702f40444021814200848398023008a00840848079017a3e4471f86390a5610d4214952f019603fc0b78581278a46dc1f580db2a0a18b424187fd0e3614fc06780ee808b0114050c021021201d61ea91c4808b008483980230c7210a401083a3021201e405e80451c7e46fc721804b236e4eb43fe84970eb614fca9796590b0221fca1485c92869012e31c8429019501160108f908047026c010c109008a0084011803f0a5602741e480e920a900fe1ea90708047021c010c0450212008401183d50076015c04887630ebe1e743ac8113038200fc8da845f0246472201fc0910eb61d9c3b1874d1c6e38ec132924928d2028c189802b1a42034c85d40238042042401183d5017a3e3a011c02102120f540384021808a10cc010803f0c721b6c02587fd0a7e01d42c08e5b285205bc2df830d0d7e197401180db01fd01d622f812322f5012e01f86390042011404e810f0db615148b8403f8212008404680792e2900860228433021201e40108639017a14ac21a8d7d007e11b47c5804b07923dbc2c0887f018228141dd807507d6036c7ca84830c5a1bb438d8d07019e1c2434880ee807f18e42a24021808a042400783c900de00fc01c800b10fe008403f86ed281602bc24c815f0142132a01fd4d1007e1164071806c813317340799200808b0114053906e808b0264053804508be048c8e14045814e01148d94099814e026405e8f8c814f02ec05340ab87aa46d2053c109008a026406f80ac8133025c022810900ae085402b80ab014e0264083c421074603649df92090916006424e849b072e0e542a485410ca501160228109021a0f5429680bb022a46f2069c0910ec61ee40ff817902f6030c3af87730eb61e043a6826514964e1409c81bb2b7a0a2c18c810701a61d2a08ac4031409044e01d96492e4a43dc0e583ae821b042402280bd07aa01e47c78429013a18e4730404582120f2404b842100ae01bc022810d015e127c904410da4c652740bb8313290104260328ec300ca043408486b31da104360848105021a3b0c77795290ec6144c05d8eeb02230274a278eed021f14ac074410d817e0412085d5290ec6144c525944f084246f2084c105017e02f473641058006019a07fc52b2d8903ee25580c92b6e507a07cc0bd000d03b618580ec81ef0994b21403fa5d600fa079d35524d903662e6826501b103c691c876704ca492409d9518819f4b7cb1c408381d2005643f80150b0210a40d68082808f14b420180470642033a077c16f0b0218e4a14921b0b7d0146201805081d318e450283eb01c1039e31c84290b020eec316950527d9038621485810ba621fa06ec08b09560d4a012c3f50049036e38f83eb07d20fb421483ab08820e2cbc14047880610a402340d98842127cbc493aa81af100c0c896bd26e903462018d930dfe4dd2067c4ab01164c64a51404d809a1da2017c427005d033621182710aaa5882065c52d0806111a012c02528f9030616e8120806700cca1240b98342001a04ac637000d024e2fc812680f711243b4406b88460452032c0bf000500ce2028006804b10a4003402382420b9200ec01d004602f401c40239f16007601180bd003a016405c820b284e00949dd87690f5256e403640258846509c05c861301820194019826d00d601ec04a401d817232bc02c8423004a015c9dd81c70ed201b442692eb016a4efc00e848a804b02e4049802500ca4bac05a9489109659c40354025817209b42e5835528a6116442594d1100602549d1806a80470094007852d1e1e008ca598425008702fc0654023804a003c2968403017e032c2128e5b088e01dc7368f9100863e5402b85cb04da06141ef85710e261c54a8283bf07763e3400a801f0046120cad880510332045c0c8931503ea) (ReplayFast.packedGroup 6 0x47b0800f000a3e4c7c885cb003239b40248009092a126438982631e69006e0008f8d001e00147c98f911ec2125c00c80491cd9006605f8002801f0014000800f1f1a00647c780030c76101407f401980023d84000800307aa0112007c003000202fc7368f61001e4eec3b88020801f00047c94003800600040074003808600642118039005e006c0178003012e037c0334039807200640218003013602bc0338757277601ec05a40398006010c21180af00ce126402b920880330064017c09b000600bc02b8066805f010c91487690f52509c9db806c8033006405a80030086582c42587672776019a00cc0190136509c00180430846021c033806d0112015c1d186208033010c211802f00e601f46b9806b1b86031c00c80eb0e324bfc030805f06f6086c9f0402f80da0274002827b008609b425c824d010e11b4044845f1871006e13284b1293e51040bb8313009a02a2004c0572eb900060008005008e3bc401c804f008e00bc02180091c8a41d47248347007e46e420184a500a249ccb26856d0dce006c9a091ca807f011c01780430a56013c01f91cb1cae015201fc047005e002483a89d5217e00dcb7e87610f5a1d8c289849902c600fc8e7404f879245e2023c001017e010a01cc005229900be000802e8043108c2e88020805f00e400291c10842006e13280b2802b00f40b493f28013002400a8057007a348a004c043002a015c01e804f000a002469191b88013006c066801b000a473c2f0812308be002200dc04f00a6005402b8047236e00148dc802f23664eec3b7885d2376006c8dc402f880a022c29584270962063c01789ff0a21014e00a93ad0eb61d9c029805d008e12c40c784270a56144400a93ad0eb61d9c04580ff06b6555c04584b1084e14441ad805a80bb00549d6875b0ece0174002968e80bb00549d6875b0ece0982029c405000a555a023c0531a42013c00a8057007a001400483a329c604743b1875b0ebe1d843dc87670f021dcc3d693bb2396011c72391b9217e138422f80c325fa131c09180e50e8605ec0bc809f023207fc9cc4009800a452c004914c80a7005402b80530eb61d9c02e80052452011a02ec0530eb61d9c00a852b084e02e402dd4b32776453402ac3d5238d014e690804f275a538c8a2404f809e14b42018015007a035400280532562528c34980910eb61d9c02a81772d26498a02ac12f014a108c8e04053800a013c00a8057007a348c023404f809e005402b803d01aa014c0028d23217d014e213852d01ae53b2027c03d02b6023c00a875b0ece014caae804e80a7056c00a80570f021d9c97e8177026e4eec2968403140a005403c80d5068e011c2138545094a56c4a598353239e0ee48e585c905ba0b340a081350796448a027d3bb000a471a023d1c123f642fa00ac105017e00547614043800a0212004cdf51be2002201cc0051de10056b168015010a02fc778403580b2002e00580b1001d002e00585e1002309ac044400d806e107c24b9407012200443a2400b8112026c042800300ce002c04b800d083e01041d18091280e1d8c24f874d015e5ad4a6a400d81120e8c042809b0016025c20f800300ce00e424b9406801702240208085032e002c14d93cf016a47bc133805b0069002e042800300ce065c0058071079e4c84037400b8112149c036804101221d8c3a694d50626002c24880ae8017022402080910ec61d3491081b5001a1d7c3b985050f66099c2af80390206058c05a824f1e5a002c043804f01c900d6ae880ae800b00540028089017a3d8404e803500c6452405f955d1d850056021805d002a14ac05c80350086017400280bf013a3bbc0318074802b00d4021805d000a02fc034807f002a0154023804100a60f547758e9f0ce63ba2029ceed237a42ec34091b4808f02041ea8081000a00d4021805d00d2005402a8405017e354402980471d5a52ac2a38763075e1e7405c81ad26b10206002803500860174034801500aa101405f8eed1c72014c72f90f680ab001401a804300ba01a400a805480a7022c01984b3096a032421780950bae542402997352b024fec303869505cd005600a8e5680ff00d42178069012a010c065805c80d300d4021805d000a02fc04e8eef010601d202ec0070135010e01a8069000a02fc04e805d00c602644ea8043008202443ad87630e9a144c08885cd289e481407880f71c7238f487b911f014202049e0807e8143100c93980d108b217742c389a92c1d026604e8005006a01740348063021502060558ee880ff47241ea8ef280d3017400185e1011a5c5202ec035000a027402e80bd017e39b41ea8f8f00c7043c041405d8006019c02b8005001e1e9c02e89d508c602bc01c807f093209942e6805700e61bb41fc93c10bce026405a884b10a2215403682b30ece48e407887ad0f7609344de95191642132cade81b9037605e4343845b2431017603e807300ba025a023d7251dda087c75640439d3e0f5485d4035808601a401a912b017e178c7614035808601a401a8047014245dc7688095080a0994059842101fe45ca01ac04300820e8c01a8069000a011c0508e0f1c16428c76895290b9a099406c83d50ec6088402d917322ea144c870911125be03448b893c122f5011e05f8068806b0014021803513aa45cc210912b00820244132875b0166)) (q (ReplayFast.packedGroup 5 0x4c01583c9002600ac00d852d0092395c02a4013817e006a006c003001700ac0298047007e003400780078052005c0038013001614ac21380bf296601540104017800e005600580bf07aa0072009c007002e011c0048015000e00d44ea8007008a004c003845f000b048c0024015800e00040188007006a001c0058015017a011c012933f0ec6144c1ea802f006e00e61e48048806f001c005801300c600fcb2b8004802b001c00480130932001c2708031006e030c00b8047267e1e14434875f06ea1dcc01a845f2eaa005409180430f2e027a01bc007008900c600580bf0057001c00e4029800e00d2009c0070006001c0098027808e005e05e800a8027002c01b80270056004c2528403011a001c01c825b04b249ccb268017086e1b9c02b8044802f1a4c29484270806111c03b80bf07fe00a400b801f094a067c92595b10a1a112c974815d290a00c40d185890a6a03b201cc00b017e00dc0098529094a00e40cf924b035656c4b2689930f8e1b4c349957106be1c2a01cc52912d6109c201844709c2228c062882f105a1dec3c880390f8e4abc4af895706e6010c48381a500760bcc4b1404381fa014201dc08b24ee25a446781011a42047a01cc08b0a52129427095b103320694b26972b12d6260c4af89630e6a00ea01bc00b0806109c25283530b9202fc01b802b00165b049bb4037808200dc761402b800e004c0044025800e0022009c00b279e004c01584270806001c02c802500720e642398043009e013439183150706016a01cd3cf000e00e40058007279e004c015805900be14a405c402580b2002c9e780130056001cad8819900ba009402f804e804b0254012405fa622013202ec05900164f3c009802b0a52129420180070732010c027804d062a058402d972116d1004e201842701ea004c1c395b080b3002c003861304f6109c20184a500b20d4c294933904ce017461f809326e901762f6854480b71294294800b084e4ce402d8c4f189a1cec628809318a5016e0058403084e14a425283530bda5b1202cd3cf0806099c4ce8957254e4dd2003c0b7000d015e01e813880ab0f540174053817a006a008c4291cc1002e00d80078016001c008400180023ef2028c001030d013e0008fe0809b00047e2404980023fc2023c0011e1d01160008fb48087000480f403f8002404201cc0011fb900d60008fe6805f0004806402180023a0a00ec0011cf9002e005801b8002016200cc001000e00d2007c00120150026000900e800b00048094003a012000600280030002027400e8042800b02f40018001013a00740028f928007002405e80028013000c00d852b084e) (q (ReplayFast.packedGroup 3 0x16002801b017e0032002c0030092000400d852d1cae00ba001c01500690006032802b0016002401a8053008e0e8c0018005267e1d8c3ad874d002200fc00385cb001e532400097172ab5004601a802b0016014c1ea802f0036000c31c80108017004c01a8005003600ac00583d5005e018c01c4005800e00740078497008a00d400b80050012014c0118046800b011401a845f00a600140234017802e000c007804500a6011c01e8169006a00b401f401d8006005e01a8017004e002400e8013000e00ac01f800f003601042e5932d0dce4cfc3ad83a3083e1f3c24a964c803b0074025801a803b004c02a802a802f) (ReplayFast.packedGroup 1 0x800300310006001808904d60002001c0b70003006c05f802b006a0f24001802f0092000400285d70036039c43f801f0065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35161 : (runProg 6 (evenMask 217) (s35161,get4 s35161 0) p35161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h56 h72 h78 h80 h85 h98 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7147,(R u1 Z3 1)⟩,⟨(R u27 Z951 27),Z4552,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1904 101),Z5328,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,(R Z6564 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z173 72),Z3875,(R Z7282 u128 128),(R u72 Z173 72)⟩,⟨(R Z1200 u85 85),(R Z4910 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2195 u44 44),(R Z5528 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),Z6743,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4186 u78 78),Z7564,(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),(R Z5067 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R Z5798 u56 56),Z2420,Z2420⟩,⟨Z3201,(R Z6877 u128 128),Z3201,Z3201⟩⟩,⟨⟨Z744,(R Z4364 u22 22),Z7784,Z744⟩,⟨(R u91 Z1585 91),(R Z5170 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,Z6077,Z2626,Z2626⟩,⟨Z3441,Z7011,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3746,Z7177,(R u65 Z25 65)⟩,⟨Z1005,Z4640,Z1005,Z1005⟩,⟨(R u37 Z1973 37),Z5388,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2834,Z6606,Z2834,Z2834⟩⟩,⟨⟨Z320,Z4060,Z7362,Z320⟩,⟨Z1324,Z4932,Z1324,Z1324⟩,⟨(R u37 Z2294 37),Z5589,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6773,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4230,(R (R Z7715 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1483,(R (R Z5089 u22 22) u78 78),Z1483,Z1483⟩,⟨(R (R Z2457 u16 16) u44 44),Z5851,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3258 u128 128),Z6908,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z809 80),Z4410,Z7805,(R u80 Z809 80)⟩,⟨Z1659,(R (R Z5188 u56 56) u78 78),Z1659,Z1659⟩,⟨Z2656,Z6162,Z2656,Z2656⟩,⟨Z3508,Z7029,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z7242,(R u1 Z42 1)⟩,⟨(R u21 Z1055 21),Z4676,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u72 Z2052 72),(R Z5428 u22 22),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6643 u44 44) u108 108),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4116,(R (R (R Z7382 u44 44) u108 108) u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨Z1357,(R Z4987 u56 56),Z1357,Z1357⟩,⟨Z2345,Z5636,Z2345,Z2345⟩,⟨(R Z3102 u108 108),(R Z6840 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z628,Z4280,(R Z7746 u98 98),Z628⟩,⟨Z1516,(R Z5112 u78 78),Z1516,Z1516⟩,⟨Z2547,Z5974,Z2547,Z2547⟩,⟨(R Z3288 u56 56),(R Z6931 u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z883,Z4452,(R (R Z7825 u44 44) u108 108),Z883⟩,⟨(R Z1815 u100 100),Z5227,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2695,Z6365,Z2695,Z2695⟩,⟨Z3566,Z7064,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7266,(R u1 Z100 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4714 u56 56),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2137,(R (R Z5490 u22 22) u56 56),Z2137,Z2137⟩,⟨(R u121 Z2937 121),(R Z6710 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z478,(R Z4146 u78 78),(R (R Z7532 u44 44) u108 108),Z478⟩,⟨(R u91 Z1390 91),Z5039,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z5695,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z6858,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z679,(R Z4324 u22 22),(R (R Z7768 u98 98) u128 128),Z679⟩,⟨Z1548,(R Z5133 u78 78),Z1548,Z1548⟩,⟨Z2582,(R Z6026 u128 128),Z2582,Z2582⟩,⟨Z3376,(R (R (R Z6994 u44 44) u98 98) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z925,Z4508,Z925,Z925⟩,⟨(R u37 Z1885 37),Z5285,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R (R Z6507 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3602,Z7126,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R (R Z7152 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z4598,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1940 101),Z5335,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,(R (R Z6573 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3880,(R (R Z7313 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z4915 u78 78),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2214,(R Z5555 u56 56),Z2214,Z2214⟩,⟨(R u121 Z2973 121),(R Z6754 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4196 u22 22),(R Z7691 u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),(R Z5071 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z5814,Z2427,Z2427⟩,⟨(R Z3205 u128 128),(R Z6891 u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z751 80),Z4374,Z7789,(R u80 Z751 80)⟩,⟨(R u91 Z1592 91),(R (R Z5174 u56 56) u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2636,Z6094,Z2636,Z2636⟩,⟨Z3451,(R Z7015 u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7181 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1019,Z4652,Z1019,Z1019⟩,⟨(R u101 Z1987 101),Z5403,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2841,Z6614,Z2841,Z2841⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4072,(R Z7369 u128 128),(R (R Z324 u5 5) u8 8)⟩,⟨Z1332,Z4940,Z1332,Z1332⟩,⟨(R u101 Z2310 101),(R Z5594 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6797,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z593,Z4242,(R Z7733 u98 98),Z593⟩,⟨Z1496,(R (R Z5095 u22 22) u78 78),Z1496,Z1496⟩,⟨(R u80 Z2465 80),(R Z5857 u56 56),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3263,Z6913,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z813 80),Z4418,Z7810,(R u80 Z813 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5192 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2663 36),(R Z6194 u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3519,(R Z7036 u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R (R (R Z7250 u44 44) u98 98) u108 108),(R u65 Z62 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4684,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),(R (R Z5439 u22 22) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2917 57),(R (R Z6648 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u78 78),Z7392,(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),Z4995,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R Z5649 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3111 57),(R Z6844 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4292,(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z642 u5 5)⟩,⟨(R Z1524 u22 22),(R Z5118 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2558,Z5993,Z2558,Z2558⟩,⟨Z3322,(R (R Z6952 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z908 u22 22),Z4464,(R (R (R Z7829 u44 44) u108 108) u128 128),(R Z908 u22 22)⟩,⟨(R u36 Z1822 36),Z5240,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2700,Z6370,Z2700,Z2700⟩,⟨Z3572,(R Z7085 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7270,(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),Z4722,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2162,(R Z5500 u22 22),Z2162,Z2162⟩,⟨(R u121 Z2941 121),Z6722,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z488,(R Z4162 u78 78),Z7540,Z488⟩,⟨(R u27 Z1395 27),Z5045,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z5705,Z2389,Z2389⟩,⟨Z3160,(R (R Z6863 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z689,(R Z4338 u22 22),Z7772,Z689⟩,⟨(R Z1552 u78 78),(R Z5137 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2590 u98 98),(R Z6061 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3384,(R Z6999 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z929,Z4526,Z929,Z929⟩,⟨(R u101 Z1891 101),Z5293,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6537 u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3615,(R Z7131 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R (R Z7156 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R Z4608 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),Z5349,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z6586,Z2805,Z2805⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3892,Z7347,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4919 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),Z5570,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),Z6758,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4204,(R (R Z7698 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1446,(R Z5076 u78 78),Z1446,Z1446⟩,⟨Z2432,Z5840,Z2432,Z2432⟩,⟨(R Z3210 u128 128),Z6895,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4388,(R Z7796 u128 128),(R u80 Z755 80)⟩,⟨Z1603,(R Z5178 u78 78),Z1603,Z1603⟩,⟨Z2644,(R Z6130 u98 98),Z2644,Z2644⟩,⟨Z3460,(R (R Z7019 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7187 u128 128),(R u65 Z33 65)⟩,⟨Z1031,(R Z4660 u56 56),Z1031,Z1031⟩,⟨(R u101 Z1997 101),(R Z5408 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2856,(R Z6626 u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4094,Z7374,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1348,Z4967,Z1348,Z1348⟩,⟨(R u101 Z2317 101),Z5601,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3073 u44 44),Z6801,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z605,Z4250,(R Z7737 u98 98),Z605⟩,⟨Z1501,(R (R Z5100 u22 22) u78 78),Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R Z5865 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3270,Z6923,Z3270,Z3270⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4426,(R Z7817 u128 128),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1765,Z5202,Z1765,Z1765⟩,⟨Z2678,Z6211,Z2678,Z2678⟩,⟨Z3545,Z7044,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R Z7255 u98 98),(R u65 Z67 65)⟩,⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R u121 Z2102 121),(R (R Z5450 u22 22) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2928 57),Z6674,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4132 u22 22) u78 78),(R Z7522 u98 98),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z5000,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z5674,Z2358,Z2358⟩,⟨(R u57 Z3123 57),(R (R Z6849 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z665 u78 78),Z4304,(R Z7754 u98 98),(R Z665 u78 78)⟩,⟨Z1531,(R Z5122 u78 78),Z1531,Z1531⟩,⟨Z2564,(R (R Z6002 u44 44) u108 108),Z2564,Z2564⟩,⟨Z3339,(R Z6982 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z913,Z4480,Z7833,Z913⟩,⟨(R u36 Z1830 36),Z5245,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6377,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3578,Z7089,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7274 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u21 Z1164 21),Z4730,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5506 u22 22),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z6726,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4170 u78 78),Z7544,(R Z507 u78 78)⟩,⟨(R u27 Z1399 27),(R Z5057 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,Z5736,Z2403,Z2403⟩,⟨Z3174,(R (R Z6867 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R Z694 u16 16),(R Z4348 u22 22),(R (R Z7776 u44 44) u108 108),(R Z694 u16 16)⟩,⟨(R u27 Z1560 27),(R (R Z5144 u56 56) u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,Z6065,Z2594,Z2594⟩,⟨Z3390,Z7003,Z3390,Z3390⟩⟩,⟨⟨Z933,Z4536,Z933,Z933⟩,⟨(R u101 Z1895 101),Z5297,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2788,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2788,Z2788⟩,⟨Z3620,(R (R Z7138 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7160,(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z4620,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1969 37),Z5360,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2828 u56 56),(R (R Z6601 u44 44) u108 108),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4052 u78 78),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u72 Z289 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4925,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),Z5578,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),(R Z6769 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z579,Z4220,(R (R Z7705 u44 44) u108 108),Z579⟩,⟨(R u21 Z1467 21),(R Z5083 u78 78),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,(R Z5847 u56 56),Z2437,Z2437⟩,⟨Z3237,(R Z6900 u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z760 80),Z4398,(R (R Z7800 u44 44) u108 108),(R u80 Z760 80)⟩,⟨(R Z1629 u16 16),(R (R Z5183 u56 56) u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2649,(R (R Z6141 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3489,Z7023,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R (R Z7208 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z4667,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2009,(R Z5422 u22 22),Z2009,Z2009⟩,⟨Z2891,(R (R Z6638 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4106 u56 56),(R (R Z7378 u44 44) u108 108),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1353,Z4983,Z1353,Z1353⟩,⟨Z2329,Z5630,Z2329,Z2329⟩,⟨Z3093,(R (R Z6832 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z619,Z4260,(R Z7742 u98 98),Z619⟩,⟨Z1507,(R Z5107 u78 78),Z1507,Z1507⟩,⟨(R u121 Z2525 121),(R Z5871 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3277,Z6927,Z3277,Z3277⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4442,(R (R Z7821 u44 44) u108 108),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1811,Z5206,Z1811,Z1811⟩,⟨Z2686,Z6262,Z2686,Z2686⟩,⟨Z3550,Z7059,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,Z7261,(R u1 Z90 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4704,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2117,(R Z5462 u22 22),Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R Z6698 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z471,(R Z4138 u78 78),(R Z7526 u98 98),Z471⟩,⟨(R u91 Z1385 91),Z5034,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2378 u78 78),Z5690,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3138 121),Z6854,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z670,(R Z4316 u22 22),(R Z7759 u98 98),Z670⟩,⟨Z1539,(R Z5127 u78 78),Z1539,Z1539⟩,⟨Z2571,Z6016,Z2571,Z2571⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨Z920,(R Z4500 u56 56),Z920,Z920⟩,⟨(R u37 Z1879 37),Z5255,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2732 101),(R Z6494 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3593,(R Z7118 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7278,Z141⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4906 u22 22) u78 78),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2181,Z5516,Z2181,Z2181⟩,⟨(R u57 Z2949 57),Z6737,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4178 u78 78),(R (R Z7550 u44 44) u108 108),(R Z511 u78 78)⟩,⟨(R u27 Z1403 27),(R Z5061 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,(R Z5748 u56 56),Z2414,Z2414⟩,⟨Z3183,Z6871,Z3183,Z3183⟩⟩,⟨⟨Z735,(R (R Z4356 u22 22) u56 56),(R (R Z7780 u44 44) u108 108),Z735⟩,⟨(R u27 Z1570 27),(R Z5162 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2619,Z6072,Z2619,Z2619⟩,⟨Z3433,Z7007,Z3433,Z3433⟩⟩,⟨⟨(R u27 Z938 27),Z4544,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1899 101),Z5305,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2793,(R Z6546 u98 98),Z2793,Z2793⟩,⟨Z3637,Z7143,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z7149,(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4592,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1933 101),Z5329,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2798,(R (R Z6566 u98 98) u128 128),Z2798,Z2798⟩⟩,⟨⟨(R u72 Z184 72),Z3876,(R Z7310 u98 98),(R u72 Z184 72)⟩,⟨(R u24 Z1206 24),(R Z4912 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2207,Z5529,Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z6744,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4188 u78 78),(R Z7566 u128 128),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R Z5068 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2421,Z5799,Z2421,Z2421⟩,⟨Z3202,(R Z6880 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z745 u16 16),(R Z4366 u22 22),Z7785,(R Z745 u16 16)⟩,⟨(R u91 Z1586 91),(R Z5171 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,Z6086,Z2627,Z2627⟩,⟨Z3443,Z7012,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3747,(R Z7178 u98 98),(R u65 Z26 65)⟩,⟨(R u24 Z1008 24),Z4644,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1974 37),Z5398,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2837,Z6607,Z2837,Z2837⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4062 u22 22),(R (R Z7363 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨Z1329,Z4934,Z1329,Z1329⟩,⟨(R u37 Z2296 37),Z5591,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6774,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4232,(R (R Z7716 u44 44) u108 108),(R (R Z590 u16 16) u44 44)⟩,⟨Z1489,(R (R Z5090 u22 22) u78 78),Z1489,Z1489⟩,⟨(R (R Z2458 u16 16) u44 44),Z5852,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R Z3259 u128 128),Z6909,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z810 80),Z4412,Z7806,(R u80 Z810 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5189 u56 56) u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2657 36),(R Z6166 u128 128),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3512,(R Z7030 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,Z7244,(R u1 Z43 1)⟩,⟨(R u21 Z1057 21),(R Z4678 u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u72 Z2053 72),(R Z5430 u22 22),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z6644 u44 44) u108 108),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),Z4120,Z7383,(R u1 Z411 1)⟩,⟨Z1358,Z4989,Z1358,Z1358⟩,⟨Z2348,(R Z5639 u56 56),Z2348,Z2348⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z6841 u44 44) u98 98) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z630,Z4284,(R (R Z7747 u98 98) u128 128),Z630⟩,⟨Z1519,(R Z5113 u78 78),Z1519,Z1519⟩,⟨Z2553,(R Z5989 u98 98),Z2553,Z2553⟩,⟨Z3317,(R Z6949 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z898,(R Z4454 u56 56),(R (R (R Z7826 u44 44) u108 108) u128 128),Z898⟩,⟨Z1817,Z5228,Z1817,Z1817⟩,⟨(R Z2696 u100 100),Z6366,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3568,Z7065,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,Z7267,(R u1 Z101 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4716 u56 56),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2138 u44 44),(R Z5491 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2938 121),Z6714,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z480,(R Z4148 u78 78),Z7536,Z480⟩,⟨(R u91 Z1391 91),Z5040,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2385,Z5699,Z2385,Z2385⟩,⟨(R u121 Z3150 121),Z6859,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,(R Z4326 u22 22),(R (R Z7769 u44 44) u108 108),Z680⟩,⟨(R Z1549 u78 78),(R (R Z5134 u56 56) u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2585,(R Z6027 u128 128),Z2585,Z2585⟩,⟨Z3378,(R Z6995 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z926,Z4512,Z926,Z926⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5289,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6526,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3603,(R Z7128 u98 98),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R (R Z7153 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z4600,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1941 101),Z5337,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,(R (R Z6574 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3881,(R Z7343 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4916 u78 78),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2217 u108 108),Z5567,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),Z6755,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4198,(R Z7693 u98 98),(R u91 Z550 91)⟩,⟨(R u91 Z1428 91),(R Z5072 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,(R Z5819 u56 56),Z2429,Z2429⟩,⟨(R Z3206 u128 128),Z6892,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z752 80),Z4376,Z7791,(R u80 Z752 80)⟩,⟨(R u91 Z1596 91),(R Z5175 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,(R Z6098 u128 128),Z2639,Z2639⟩,⟨Z3452,(R (R Z7016 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7182,(R u65 Z30 65)⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨(R u101 Z1988 101),(R Z5404 u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2850,Z6618,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z334 72),Z4076,(R (R Z7370 u44 44) u108 108),(R u72 Z334 72)⟩,⟨Z1344,Z4945,Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z5595,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6798,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4244,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u80 Z596 80)⟩,⟨(R Z1498 u85 85),(R (R Z5096 u22 22) u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u80 Z2470 80),(R Z5858 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3265,(R Z6916 u128 128),Z3265,Z3265⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4420,Z7812,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5195,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u36 Z2667 36),(R Z6196 u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3521,Z7037,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R Z7251 u98 98),(R u65 Z63 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4686,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),(R Z5441 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2923 57),(R (R (R Z6651 u44 44) u108 108) u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4126 u78 78),(R Z7512 u98 98),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),Z4996,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z5650,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3112 57),(R Z6846 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4294,(R (R (R Z7751 u44 44) u98 98) u108 108),(R Z643 u5 5)⟩,⟨Z1527,(R Z5119 u78 78),Z1527,Z1527⟩,⟨Z2560,Z5995,Z2560,Z2560⟩,⟨Z3323,Z6953,Z3323,Z3323⟩⟩,⟨⟨(R Z909 u22 22),Z4468,(R (R Z7830 u44 44) u108 108),(R Z909 u22 22)⟩,⟨(R u36 Z1824 36),Z5241,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u37 Z2703 37),Z6371,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3574,Z7086,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R Z7271 u128 128),(R u65 Z118 65)⟩,⟨(R u24 Z1155 24),Z4724,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5503 u22 22) u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),Z6723,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z495,(R Z4164 u78 78),Z7541,Z495⟩,⟨(R u27 Z1396 27),Z5048,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R Z5721 u56 56),Z2392,Z2392⟩,⟨Z3170,(R (R Z6864 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨Z690,(R Z4342 u22 22),Z7773,Z690⟩,⟨(R u27 Z1554 27),(R Z5139 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2591 u98 98),(R Z6062 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3385,(R (R Z7000 u98 98) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z930,Z4528,Z930,Z930⟩,⟨(R u101 Z1892 101),(R Z5294 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2781,(R Z6538 u98 98),Z2781,Z2781⟩,⟨Z3616,(R Z7132 u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R (R Z7157 u44 44) u108 108) u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),Z4612,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),Z5356,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z6588,Z2806,Z2806⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3903 u78 78),Z7349,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4921,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z5571,Z2222,Z2222⟩,⟨(R u121 Z2978 121),Z6760,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4206,Z7699,(R u91 Z558 91)⟩,⟨Z1447,(R Z5079 u78 78),Z1447,Z1447⟩,⟨Z2433,Z5841,Z2433,Z2433⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z757 80),Z4390,(R (R Z7797 u44 44) u108 108),(R u80 Z757 80)⟩,⟨Z1606,(R (R Z5179 u56 56) u78 78),Z1606,Z1606⟩,⟨Z2645,Z6134,Z2645,Z2645⟩,⟨Z3463,(R (R Z7020 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7205 u98 98),(R u65 Z34 65)⟩,⟨Z1035,Z4662,Z1035,Z1035⟩,⟨(R u101 Z1998 101),Z5409,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R (R Z6629 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u72 Z383 72),Z4096,Z7375,(R u72 Z383 72)⟩,⟨Z1350,Z4977,Z1350,Z1350⟩,⟨(R u101 Z2320 101),(R Z5604 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,Z6804,Z3074,Z3074⟩⟩,⟨⟨(R u80 Z608 80),Z4252,(R Z7739 u98 98),(R u80 Z608 80)⟩,⟨Z1503,(R Z5102 u78 78),Z1503,Z1503⟩,⟨(R u57 Z2499 57),Z5866,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3271,Z6924,Z3271,Z3271⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4428,(R (R Z7818 u44 44) u108 108),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u36 Z1773 36),Z5203,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2680,Z6251,Z2680,Z2680⟩,⟨Z3546,Z7045,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,Z7257,(R u65 Z69 65)⟩,⟨Z1141,(R Z4696 u56 56),Z1141,Z1141⟩,⟨(R u121 Z2106 121),(R Z5452 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z6682,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z455,(R Z4134 u78 78),(R Z7523 u98 98),Z455⟩,⟨(R u91 Z1382 91),Z5003,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,Z5675,Z2367,Z2367⟩,⟨(R u121 Z3132 121),Z6850,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4308,(R Z7755 u98 98),(R Z666 u78 78)⟩,⟨Z1533,(R (R Z5123 u56 56) u78 78),Z1533,Z1533⟩,⟨Z2565,(R (R Z6003 u44 44) u108 108),Z2565,Z2565⟩,⟨Z3341,Z6983,Z3341,Z3341⟩⟩,⟨⟨Z914,Z4488,Z7835,Z914⟩,⟨(R u36 Z1831 36),Z5251,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6390,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3579,Z7090,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R (R Z7275 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1193,Z4732,Z1193,Z1193⟩,⟨(R Z2168 u98 98),(R Z5507 u22 22),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2946,Z6727,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(R Z4172 u78 78),(R (R Z7546 u44 44) u108 108),(R Z508 u78 78)⟩,⟨(R u27 Z1400 27),(R (R Z5058 u22 22) u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,Z5737,Z2406,Z2406⟩,⟨Z3178,(R (R (R Z6868 u44 44) u108 108) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R Z695 u16 16),(R Z4352 u22 22),(R (R Z7777 u44 44) u108 108),(R Z695 u16 16)⟩,⟨(R u27 Z1564 27),(R Z5146 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2600,Z6066,Z2600,Z2600⟩,⟨Z3415,Z7004,Z3415,Z3415⟩⟩,⟨⟨Z934,(R Z4538 u56 56),Z934,Z934⟩,⟨(R u101 Z1896 101),Z5298,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2790,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2790,Z2790⟩,⟨Z3632,Z7139,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7165,(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),Z4624,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1970 37),Z5361,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),(R (R Z6602 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4054,(R Z7358 u98 98),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4929,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2287 37),Z5579,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2982 121),Z6770,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4224,(R (R Z7712 u44 44) u108 108),(R Z586 u16 16)⟩,⟨Z1470,(R (R Z5084 u56 56) u78 78),Z1470,Z1470⟩,⟨Z2438,(R Z5848 u56 56),Z2438,Z2438⟩,⟨Z3251,Z6901,Z3251,Z3251⟩⟩,⟨⟨Z770,Z4400,(R (R Z7801 u44 44) u108 108),Z770⟩,⟨(R u80 Z1635 80),(R Z5184 u78 78),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u36 Z2650 36),(R (R Z6142 u44 44) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3491,Z7025,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,Z7209,(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z4668,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2011,(R Z5425 u22 22),Z2011,Z2011⟩,⟨Z2897,(R (R Z6639 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u72 Z392 72),(R Z4108 u56 56),(R (R Z7379 u44 44) u108 108),(R u72 Z392 72)⟩,⟨Z1354,Z4984,Z1354,Z1354⟩,⟨Z2332,Z5633,Z2332,Z2332⟩,⟨(R (R Z3099 u108 108) u128 128),Z6833,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z621,Z4264,(R Z7743 u98 98),Z621⟩,⟨Z1510,(R Z5108 u78 78),Z1510,Z1510⟩,⟨(R u121 Z2529 121),Z5954,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z6928,Z3280,Z3280⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4444,(R (R (R Z7822 u44 44) u108 108) u128 128),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1812 u100 100),(R Z5214 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,Z6278,Z2688,Z2688⟩,⟨Z3551,Z7060,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7263,(R u1 Z91 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4708,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2122,(R Z5463 u22 22),Z2122,Z2122⟩,⟨(R u121 Z2933 121),Z6702,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z472,(R Z4140 u78 78),(R Z7529 u98 98),Z472⟩,⟨(R u91 Z1387 91),Z5036,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u78 78),Z5691,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3142 121),(R Z6855 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z676,(R Z4318 u22 22),(R Z7761 u98 98),Z676⟩,⟨Z1541,(R Z5129 u78 78),Z1541,Z1541⟩,⟨Z2574,Z6018,Z2574,Z2574⟩,⟨Z3372,Z6990,Z3372,Z3372⟩⟩,⟨⟨Z921,Z4502,Z921,Z921⟩,⟨(R u37 Z1880 37),Z5256,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2734 101),(R Z6496 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3595,Z7119,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z155,Z3868,Z7279,Z155⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4907 u78 78),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2185,Z5523,Z2185,Z2185⟩,⟨(R u57 Z2950 57),(R Z6738 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z512,(R Z4180 u78 78),(R (R (R Z7551 u44 44) u108 108) u128 128),Z512⟩,⟨(R u27 Z1404 27),(R Z5064 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2415,(R Z5749 u56 56),Z2415,Z2415⟩,⟨Z3192,(R Z6873 u128 128),Z3192,Z3192⟩⟩,⟨⟨Z738,(R Z4358 u22 22),(R (R (R Z7781 u44 44) u108 108) u128 128),Z738⟩,⟨(R u27 Z1572 27),(R Z5165 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2620,(R (R Z6073 u44 44) u108 108),Z2620,Z2620⟩,⟨Z3434,(R Z7008 u128 128),Z3434,Z3434⟩⟩,⟨⟨(R u27 Z941 27),Z4546,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R Z5309 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,(R Z6554 u98 98),Z2794,Z2794⟩,⟨Z3639,(R Z7144 u128 128),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z7150,(R u1 Z7 1)⟩,⟨(R u27 Z956 27),Z4594,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1934 101),Z5333,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2799,Z6570,Z2799,Z2799⟩⟩,⟨⟨(R Z191 u100 100),Z3877,Z7311,(R Z191 u100 100)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z4913 u78 78),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2209,(R Z5538 u56 56),Z2209,Z2209⟩,⟨(R u57 Z2955 57),Z6746,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4192,(R Z7688 u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),(R (R Z5069 u56 56) u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2424,Z5800,Z2424,Z2424⟩,⟨Z3203,(R Z6883 u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z747 u16 16),(R Z4368 u22 22),(R Z7786 u128 128),(R Z747 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5172 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,Z6088,Z2630,Z2630⟩,⟨Z3446,Z7013,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3749,Z7179,(R u65 Z27 65)⟩,⟨Z1013,Z4648,Z1013,Z1013⟩,⟨(R u101 Z1985 101),Z5400,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2839,Z6610,Z2839,Z2839⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4064 u22 22),Z7366,(R (R Z322 u5 5) u8 8)⟩,⟨Z1330,Z4935,Z1330,Z1330⟩,⟨(R u101 Z2304 101),Z5592,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6776,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4236,(R (R (R Z7717 u44 44) u108 108) u128 128),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),(R (R Z5091 u22 22) u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5853 u56 56),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R Z3260 u128 128),(R (R Z6910 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4414,(R Z7807 u128 128),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5190 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2661 36),Z6171,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3515,Z7032,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7248 u98 98),(R u1 Z44 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4680 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u72 Z2057 72),(R Z5431 u22 22),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z6646 u44 44) u108 108),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4122 u78 78),Z7384,(R u1 Z417 1)⟩,⟨(R u27 Z1365 27),Z4993,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2350 u38 38),Z5644,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3105,(R Z6842 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z634,Z4288,(R (R (R Z7748 u44 44) u98 98) u108 108),Z634⟩,⟨(R Z1521 u22 22),(R Z5115 u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2554,(R Z5990 u98 98),Z2554,Z2554⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨(R Z904 u22 22),(R Z4456 u56 56),(R (R Z7827 u44 44) u108 108),(R Z904 u22 22)⟩,⟨(R u36 Z1819 36),(R Z5231 u56 56),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2697 u100 100),Z6367,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3569,Z7066,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,Z7268,(R u65 Z115 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4718 u56 56),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2140 u44 44),(R Z5493 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2939 121),Z6715,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z481,(R Z4154 u78 78),Z7537,Z481⟩,⟨(R u91 Z1393 91),Z5042,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2386,Z5700,Z2386,Z2386⟩,⟨Z3155,Z6861,Z3155,Z3155⟩⟩,⟨⟨Z681,(R Z4328 u22 22),Z7770,Z681⟩,⟨(R Z1550 u78 78),(R Z5135 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2588 u98 98),Z6030,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3380,(R Z6996 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z927,Z4520,Z927,Z927⟩,⟨(R u101 Z1889 101),Z5290,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6534 u98 98),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3613,(R Z7129 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R (R Z7154 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4604,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1957 u98 98),Z5340,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2803,(R (R Z6575 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨Z247,Z3883,Z7344,Z247⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z4917 u56 56) u78 78),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2219 u108 108),(R Z5568 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z6756,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4200,(R Z7695 u98 98),(R u91 Z554 91)⟩,⟨(R u91 Z1429 91),(R Z5074 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z5829,Z2430,Z2430⟩,⟨(R Z3207 u128 128),Z6893,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z753 80),Z4378,(R Z7793 u128 128),(R u80 Z753 80)⟩,⟨(R u91 Z1597 91),(R Z5176 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,Z6114,Z2641,Z2641⟩,⟨Z3454,(R (R Z7017 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7184,(R u65 Z31 65)⟩,⟨Z1029,(R Z4658 u56 56),Z1029,Z1029⟩,⟨(R u101 Z1995 101),Z5405,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,Z6622,Z2853,Z2853⟩⟩,⟨⟨Z352,Z4080,Z7371,Z352⟩,⟨Z1345,Z4947,Z1345,Z1345⟩,⟨(R u101 Z2313 101),Z5596,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6799 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4246,(R Z7735 u98 98),(R u80 Z602 80)⟩,⟨(R Z1499 u85 85),(R (R (R Z5098 u22 22) u56 56) u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u80 Z2476 80),Z5860,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3267,Z6921,Z3267,Z3267⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4422,(R Z7814 u128 128),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u36 Z1726 36),Z5196,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2674,Z6202,Z2674,Z2674⟩,⟨Z3524,Z7039,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R Z7253 u98 98),(R u65 Z64 65)⟩,⟨Z1138,Z4688,Z1138,Z1138⟩,⟨(R u121 Z2096 121),(R Z5443 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),Z6658,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4128 u78 78),Z7513,(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z4997,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z5656,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3117 57),(R (R Z6847 u98 98) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4296,(R (R (R Z7752 u44 44) u98 98) u108 108),(R Z644 u5 5)⟩,⟨Z1528,(R Z5120 u78 78),Z1528,Z1528⟩,⟨Z2562,Z5998,Z2562,Z2562⟩,⟨Z3326,Z6954,Z3326,Z3326⟩⟩,⟨⟨Z910,Z4470,(R (R (R Z7831 u44 44) u108 108) u128 128),Z910⟩,⟨(R u36 Z1825 36),Z5242,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6373 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3575,Z7087,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R (R Z7272 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),Z4726,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z5504 u22 22) u56 56),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z6724 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z501,(R Z4166 u78 78),Z7542,Z501⟩,⟨(R u27 Z1397 27),Z5049,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2398,(R Z5734 u56 56),Z2398,Z2398⟩,⟨Z3172,(R (R Z6865 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z691,(R Z4344 u22 22),Z7774,Z691⟩,⟨(R u27 Z1558 27),(R Z5141 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2592 u98 98),(R Z6063 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3386,Z7001,Z3386,Z3386⟩⟩,⟨⟨Z931,Z4530,Z931,Z931⟩,⟨(R u101 Z1893 101),Z5295,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2783,(R Z6539 u98 98),Z2783,Z2783⟩,⟨Z3618,(R Z7133 u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7158,(R u65 Z19 65)⟩,⟨Z985,Z4614,Z985,Z985⟩,⟨(R u37 Z1961 37),Z5357,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6590,Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4050 u78 78),(R Z7353 u98 98),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4923,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,Z5572,Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R Z6763 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,Z4210,Z7701,Z560⟩,⟨(R u21 Z1455 21),(R Z5081 u78 78),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2434,(R Z5843 u56 56),Z2434,Z2434⟩,⟨Z3219,Z6897,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z758 80),Z4394,(R (R Z7798 u44 44) u108 108),(R u80 Z758 80)⟩,⟨(R u24 Z1615 24),(R Z5180 u78 78),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2646,Z6138,Z2646,Z2646⟩,⟨Z3465,(R (R (R Z7021 u44 44) u108 108) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7206,Z35⟩,⟨(R Z1036 u88 88),Z4664,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),(R Z5412 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2886,(R (R Z6631 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4100,(R Z7376 u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1351,Z4979,Z1351,Z1351⟩,⟨(R u101 Z2322 101),Z5618,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3075 u44 44),(R Z6805 u128 128),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4254 u22 22),(R (R Z7740 u98 98) u128 128),(R Z615 u108 108)⟩,⟨Z1504,(R Z5103 u78 78),Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R Z5869 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3274,(R (R Z6925 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z830,Z4436,(R (R Z7819 u44 44) u108 108),Z830⟩,⟨Z1785,(R Z5204 u56 56),Z1785,Z1785⟩,⟨Z2682,(R Z6254 u98 98),Z2682,Z2682⟩,⟨Z3547,(R (R Z7046 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R (R Z7258 u44 44) u108 108),Z88⟩,⟨(R (R Z1142 u85 85) u88 88),Z4700,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R (R Z5460 u22 22) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),Z6690,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z459,(R Z4135 u78 78),(R (R (R Z7524 u44 44) u98 98) u108 108),Z459⟩,⟨(R u91 Z1383 91),(R Z5008 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2369,Z5688,Z2369,Z2369⟩,⟨(R u121 Z3136 121),Z6851,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4312,(R Z7756 u98 98),(R Z668 u78 78)⟩,⟨Z1535,(R Z5124 u78 78),Z1535,Z1535⟩,⟨Z2567,Z6006,Z2567,Z2567⟩,⟨Z3351,(R (R Z6985 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z916,Z4490,(R Z7839 u128 128),Z916⟩,⟨(R u36 Z1834 36),Z5252,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6394,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3589,Z7093,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R (R Z7276 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1194,(R Z4904 u78 78),Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5508 u22 22),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z509,(R (R Z4174 u56 56) u78 78),(R (R Z7547 u44 44) u108 108),Z509⟩,⟨(R u27 Z1401 27),(R Z5059 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,(R Z5739 u56 56),Z2409,Z2409⟩,⟨Z3180,Z6869,Z3180,Z3180⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4354 u22 22) u56 56),(R (R Z7778 u44 44) u108 108),(R Z697 u16 16)⟩,⟨(R u27 Z1565 27),(R Z5158 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2616,Z6067,Z2616,Z2616⟩,⟨Z3417,Z7005,Z3417,Z3417⟩⟩,⟨⟨Z935,(R Z4540 u56 56),Z935,Z935⟩,⟨(R u101 Z1897 101),Z5300,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2791,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2791,Z2791⟩,⟨Z3633,Z7140,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R Z7169 u128 128),(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),Z4632,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1971 37),(R Z5369 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2830 u56 56),(R (R Z6603 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z300,Z4055,(R Z7359 u98 98),Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4930,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),(R Z5582 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2998,Z6771,Z2998,Z2998⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4226,(R (R Z7713 u44 44) u108 108),(R (R Z587 u16 16) u44 44)⟩,⟨Z1476,(R Z5085 u78 78),Z1476,Z1476⟩,⟨Z2443,(R Z5849 u56 56),Z2443,Z2443⟩,⟨Z3252,Z6906,Z3252,Z3252⟩⟩,⟨⟨Z776,(R Z4406 u56 56),(R (R (R Z7802 u44 44) u108 108) u128 128),Z776⟩,⟨(R u80 Z1644 80),(R Z5185 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2651,Z6154,Z2651,Z2651⟩,⟨Z3495,(R Z7026 u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R Z7238 u98 98),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),Z4670,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5426 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6640 u44 44) u108 108),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4112,(R (R Z7380 u44 44) u108 108),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1355,Z4985,Z1355,Z1355⟩,⟨Z2341,(R Z5634 u56 56),Z2341,Z2341⟩,⟨(R Z3100 u128 128),Z6835,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z622,Z4268,(R Z7744 u98 98),Z622⟩,⟨Z1512,(R Z5109 u78 78),Z1512,Z1512⟩,⟨Z2537,Z5958,Z2537,Z2537⟩,⟨Z3283,Z6929,Z3283,Z3283⟩⟩,⟨⟨(R u65 Z859 65),Z4446,(R (R Z7823 u44 44) u108 108),(R u65 Z859 65)⟩,⟨(R Z1813 u100 100),(R Z5215 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,(R Z6362 u98 98),Z2691,Z2691⟩,⟨Z3563,(R (R Z7061 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R Z7264 u128 128),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R Z4710 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2126,(R Z5481 u22 22),Z2126,Z2126⟩,⟨(R u121 Z2934 121),Z6704,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z473,(R Z4142 u78 78),(R (R Z7530 u98 98) u128 128),Z473⟩,⟨(R u91 Z1388 91),Z5037,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u78 78),Z5693,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3143 121),(R (R Z6856 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z677,(R Z4320 u22 22),(R Z7764 u98 98),Z677⟩,⟨Z1544,(R Z5131 u78 78),Z1544,Z1544⟩,⟨Z2578,Z6022,Z2578,Z2578⟩,⟨Z3373,(R Z6992 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z922,Z4504,Z922,Z922⟩,⟨(R u37 Z1882 37),(R Z5264 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2738 101),Z6497,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3596,(R (R Z7121 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3873,Z7280,(R u36 Z161 36)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4908 u78 78),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2193 u44 44),Z5525,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z6741 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4182 u78 78),Z7554,(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R Z5065 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2416,Z5750,Z2416,Z2416⟩,⟨Z3193,Z6874,Z3193,Z3193⟩⟩,⟨⟨Z739,(R Z4360 u22 22),Z7782,Z739⟩,⟨(R u91 Z1580 91),(R Z5166 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,(R (R Z6074 u44 44) u108 108),Z2621,Z2621⟩,⟨Z3437,(R (R Z7009 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u27 Z945 27),Z4548,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z5310,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2795,(R Z6556 u98 98),Z2795,Z2795⟩,⟨Z3641,(R (R Z7145 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7151 u128 128),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z4596,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1939 101),Z5334,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,Z6572,Z2800,Z2800⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3879,Z7312,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z4914 u78 78),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2211,Z5552,Z2211,Z2211⟩,⟨(R u57 Z2956 57),(R Z6747 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4194 u22 22),(R (R (R Z7690 u44 44) u98 98) u108 108),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R Z5070 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2425,(R Z5812 u56 56),Z2425,Z2425⟩,⟨Z3204,Z6890,Z3204,Z3204⟩⟩,⟨⟨(R Z749 u16 16),Z4372,Z7787,(R Z749 u16 16)⟩,⟨(R u91 Z1591 91),(R Z5173 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z6090,Z2632,Z2632⟩,⟨Z3447,Z7014,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7180,(R u65 Z28 65)⟩,⟨Z1018,Z4650,Z1018,Z1018⟩,⟨(R u101 Z1986 101),Z5401,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2840,Z6612,Z2840,Z2840⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4068,Z7368,(R (R Z323 u5 5) u8 8)⟩,⟨Z1331,Z4939,Z1331,Z1331⟩,⟨(R u101 Z2307 101),Z5593,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6778 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4240 u56 56),Z7719,(R u80 Z592 80)⟩,⟨(R Z1495 u85 85),(R (R Z5093 u22 22) u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2463,Z5854,Z2463,Z2463⟩,⟨(R Z3262 u128 128),Z6911,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4416,Z7808,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5191 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2662,Z6178,Z2662,Z2662⟩,⟨Z3517,(R Z7033 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R Z7249 u98 98),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4682,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R Z2058 u100 100),(R Z5432 u22 22),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u57 Z2916 57),(R (R Z6647 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4123 u78 78),(R Z7387 u128 128),(R u65 Z434 65)⟩,⟨(R u27 Z1374 27),Z4994,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2351 u38 38),(R Z5648 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3106 57),(R Z6843 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4290,(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z640 u5 5)⟩,⟨(R Z1522 u22 22),(R Z5116 u78 78),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2557,(R Z5992 u98 98),Z2557,Z2557⟩,⟨Z3321,Z6951,Z3321,Z3321⟩⟩,⟨⟨(R Z906 u22 22),Z4460,(R (R Z7828 u44 44) u108 108),(R Z906 u22 22)⟩,⟨(R u36 Z1821 36),Z5235,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2699 u100 100),Z6369,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,Z7269,(R u65 Z116 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4720 u56 56),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2150,(R (R Z5495 u22 22) u56 56),Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R Z6721 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z484,(R Z4156 u78 78),(R (R Z7539 u44 44) u108 108),Z484⟩,⟨Z1394,Z5044,Z1394,Z1394⟩,⟨Z2388,(R Z5703 u56 56),Z2388,Z2388⟩,⟨Z3158,(R Z6862 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z688,(R Z4336 u22 22),Z7771,Z688⟩,⟨(R Z1551 u78 78),(R Z5136 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2589,Z6046,Z2589,Z2589⟩,⟨Z3382,(R Z6997 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z928,Z4524,Z928,Z928⟩,⟨(R u101 Z1890 101),Z5292,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6536 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3614,(R (R (R Z7130 u44 44) u98 98) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R (R Z7155 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R Z4606 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1958,Z5347,Z1958,Z1958⟩,⟨Z2804,(R (R Z6576 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3890,(R (R Z7346 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4918 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z5569,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z6757 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4202,(R (R Z7696 u98 98) u128 128),(R u91 Z555 91)⟩,⟨(R u91 Z1430 91),(R Z5075 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,(R Z5839 u56 56),Z2431,Z2431⟩,⟨(R Z3208 u128 128),(R (R Z6894 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z754 80),Z4380,(R Z7795 u128 128),(R u80 Z754 80)⟩,⟨(R u91 Z1598 91),(R Z5177 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,Z6126,Z2642,Z2642⟩,⟨Z3456,(R (R Z7018 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7185,(R u65 Z32 65)⟩,⟨Z1030,(R Z4659 u56 56),Z1030,Z1030⟩,⟨(R u101 Z1996 101),Z5406,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2855,Z6623,Z2855,Z2855⟩⟩,⟨⟨(R u72 Z380 72),Z4088,Z7372,(R u72 Z380 72)⟩,⟨Z1347,Z4949,Z1347,Z1347⟩,⟨(R u101 Z2316 101),Z5599,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,Z6800,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z603 80),Z4248,(R Z7736 u98 98),(R u80 Z603 80)⟩,⟨Z1500,(R (R Z5099 u22 22) u78 78),Z1500,Z1500⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5863 u56 56),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3268,(R Z6922 u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u80 Z822 80),Z4424,(R Z7816 u128 128),(R u80 Z822 80)⟩,⟨(R Z1737 u38 38),Z5201,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2677,Z6204,Z2677,Z2677⟩,⟨Z3525,(R Z7043 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7254 u98 98),(R u65 Z66 65)⟩,⟨Z1139,Z4690,Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R Z5447 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2926 57),Z6666,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4130 u22 22) u78 78),(R (R Z7515 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),Z4999,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R Z5659 u56 56),Z2356,Z2356⟩,⟨(R u57 Z3118 57),Z6848,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z663,(R Z4300 u56 56),(R (R (R (R Z7753 u44 44) u98 98) u108 108) u128 128),Z663⟩,⟨Z1530,(R Z5121 u78 78),Z1530,Z1530⟩,⟨Z2563,(R (R Z6001 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3337,Z6957,Z3337,Z3337⟩⟩,⟨⟨Z911,Z4472,(R (R (R Z7832 u44 44) u108 108) u128 128),Z911⟩,⟨(R u36 Z1828 36),Z5244,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u37 Z2712 37),(R (R Z6375 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3577,(R (R Z7088 u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R (R Z7273 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u21 Z1160 21),Z4728,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2166 u108 108),(R (R Z5505 u22 22) u56 56),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2944 121),Z6725,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4168 u78 78),Z7543,(R Z506 u78 78)⟩,⟨(R u27 Z1398 27),(R Z5053 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z5735,Z2401,Z2401⟩,⟨Z3173,(R (R Z6866 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R Z692 u16 16),(R Z4346 u22 22),(R Z7775 u128 128),(R Z692 u16 16)⟩,⟨(R u27 Z1559 27),(R Z5142 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2593 u98 98),(R Z6064 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3388,(R (R Z7002 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z932,Z4532,Z932,Z932⟩,⟨(R u101 Z1894 101),Z5296,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,(R Z6540 u98 98),Z2784,Z2784⟩,⟨Z3619,(R Z7135 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7159,(R u65 Z20 65)⟩,⟨Z989,Z4616,Z989,Z989⟩,⟨(R u37 Z1962 37),Z5358,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2827 u56 56),Z6594,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4051 u78 78),(R Z7354 u98 98),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4924,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z5574,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z6765,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,Z4212,Z7703,Z565⟩,⟨(R u21 Z1461 21),(R Z5082 u78 78),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2435,Z5844,Z2435,Z2435⟩,⟨Z3234,Z6899,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z759 80),Z4396,(R (R Z7799 u44 44) u108 108),(R u80 Z759 80)⟩,⟨(R u24 Z1621 24),(R Z5181 u78 78),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2647,Z6140,Z2647,Z2647⟩,⟨Z3467,Z7022,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,Z7207,(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z4666,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z2000 101),(R Z5414 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2888,(R (R Z6637 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4104,(R (R Z7377 u44 44) u108 108),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1352,Z4980,Z1352,Z1352⟩,⟨Z2325,(R Z5621 u56 56),Z2325,Z2325⟩,⟨(R Z3076 u44 44),(R Z6829 u98 98),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z618,(R Z4256 u22 22),(R (R (R Z7741 u44 44) u98 98) u108 108),Z618⟩,⟨Z1506,(R Z5106 u78 78),Z1506,Z1506⟩,⟨(R u121 Z2519 121),(R Z5870 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3276,Z6926,Z3276,Z3276⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4440,(R (R Z7820 u44 44) u108 108),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1808,Z5205,Z1808,Z1808⟩,⟨Z2684,(R Z6256 u98 98),Z2684,Z2684⟩,⟨Z3548,Z7047,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,Z7259,(R u1 Z89 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4702,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2112,(R Z5461 u22 22),Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z6694,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z462,(R Z4136 u78 78),(R Z7525 u98 98),Z462⟩,⟨(R u91 Z1384 91),Z5029,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u78 78),(R Z5689 u56 56),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3137 121),Z6852,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4314 u22 22),(R Z7757 u98 98),(R Z669 u78 78)⟩,⟨Z1537,(R Z5125 u78 78),Z1537,Z1537⟩,⟨Z2568,Z6014,Z2568,Z2568⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨Z918,(R Z4498 u56 56),(R Z7845 u128 128),Z918⟩,⟨(R u36 Z1837 36),Z5253,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u101 Z2729 101),Z6395,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3591,(R Z7094 u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R (R (R Z7277 u44 44) u108 108) u128 128),Z139⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4905 u78 78),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2170,Z5514,Z2170,Z2170⟩,⟨(R u57 Z2948 57),Z6734,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4176 u56 56) u78 78),(R (R Z7548 u44 44) u108 108),(R Z510 u78 78)⟩,⟨(R u27 Z1402 27),(R Z5060 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2411,(R Z5747 u56 56),Z2411,Z2411⟩,⟨Z3181,Z6870,Z3181,Z3181⟩⟩,⟨⟨Z724,(R (R Z4355 u22 22) u56 56),(R (R Z7779 u44 44) u108 108),Z724⟩,⟨(R u27 Z1566 27),(R (R Z5161 u56 56) u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2618,Z6070,Z2618,Z2618⟩,⟨Z3432,Z7006,Z3432,Z3432⟩⟩,⟨⟨Z936,Z4542,Z936,Z936⟩,⟨(R u101 Z1898 101),Z5304,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2792,Z2792⟩,⟨Z3635,Z7142,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3743,(R Z7172 u128 128),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),(R Z4636 u56 56),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1972 37),Z5383,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2831 u56 56),Z6605,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z317,Z4056,(R Z7360 u98 98),Z317⟩,⟨Z1307,Z4931,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R Z5583 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6772 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4228,(R (R Z7714 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨Z1477,(R Z5086 u78 78),Z1477,Z1477⟩,⟨Z2449,Z5850,Z2449,Z2449⟩,⟨Z3257,(R Z6907 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4408 u56 56),Z7804,(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5187 u56 56) u78 78),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u36 Z2655 36),Z6158,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3496,Z7027,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R (R Z7241 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u21 Z1053 21),Z4672,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u72 Z2047 72),(R (R Z5427 u22 22) u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R Z2908 u88 88),(R (R Z6642 u44 44) u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4114,(R (R Z7381 u44 44) u108 108),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1356,Z4986,Z1356,Z1356⟩,⟨Z2342,Z5635,Z2342,Z2342⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6839 u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z624,Z4272,(R Z7745 u98 98),Z624⟩,⟨Z1513,(R Z5110 u78 78),Z1513,Z1513⟩,⟨Z2541,Z5962,Z2541,Z2541⟩,⟨(R Z3286 u56 56),Z6930,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u65 Z866 65),Z4448,(R (R Z7824 u44 44) u108 108),(R u65 Z866 65)⟩,⟨(R Z1814 u100 100),(R Z5221 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),(R Z6364 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R (R Z7265 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1148,(R Z4712 u56 56),Z1148,Z1148⟩,⟨Z2135,(R Z5487 u22 22),Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R Z6706 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z475,(R Z4144 u78 78),Z7531,Z475⟩,⟨(R u91 Z1389 91),(R Z5038 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2381 u78 78),(R Z5694 u56 56),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3144 121),Z6857,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z678,(R Z4322 u22 22),(R (R Z7765 u98 98) u128 128),Z678⟩,⟨(R Z1547 u78 78),(R Z5132 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2580,(R Z6025 u128 128),Z2580,Z2580⟩,⟨Z3375,(R Z6993 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z924,Z4506,Z924,Z924⟩,⟨(R u37 Z1883 37),Z5278,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2740 101),Z6499,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3598,Z7124,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3874,Z7281,(R Z162 u8 8)⟩,⟨(R Z1199 u88 88),(R Z4909 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2194 u44 44),Z5526,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),Z6742,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4184 u78 78),Z7559,(R u27 Z520 27)⟩,⟨(R u91 Z1422 91),(R Z5066 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,Z5752,Z2418,Z2418⟩,⟨Z3194,Z6876,Z3194,Z3194⟩⟩,⟨⟨Z742,(R Z4362 u22 22),Z7783,Z742⟩,⟨(R u91 Z1584 91),(R Z5167 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,(R (R Z6076 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3439,Z7010,Z3439,Z3439⟩⟩,⟨⟨(R u27 Z947 27),Z4550,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1903 101),Z5327,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2796,(R Z6562 u98 98),Z2796,Z2796⟩,⟨Z3661,Z7146,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35161 ok35161)
